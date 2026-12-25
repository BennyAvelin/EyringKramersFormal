#!/usr/bin/env python3
"""Regenerate the Palomar entries from the frozen source and Lean's declaration graph."""

import argparse
from dataclasses import dataclass
from functools import cache
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PREFIX = "EyringKramer"
CHALLENGE = "RegistryEntries.Challenge"
SOLUTION = "RegistryEntries.Solution"
ENTRIES = {
    "two-well": ("TwoWell", ("capacity_expansion", "meanTime_expansion")),
    "tied-saddle-network": ("TiedSaddleNetwork", (
        "Multiwell.meanTime_network",
        "Multiwell.networkMeanTime_expansion",
        "Multiwell.saddleConductance_expansion",
        "Multiwell.clusterMass_expansion",
    )),
    "slow-spectrum": ("SlowSpectrum", (
        "Multiwell.Spectral.networkComparison",
        "Multiwell.Spectral.countAndGap",
        "Multiwell.Spectral.spectralExpansion",
        "Multiwell.Spectral.oneSlowWell",
    )),
    "global-comparison": ("GlobalComparison", ("Multiwell.Hierarchy.globalComparison",)),
    "absorption-and-ties": ("AbsorptionAndTies", ("Multiwell.Hierarchy.absorptionAndTies",)),
}
SUPPORT_PATHS = {
    "Multiwell.Geometry.finite_critical_sublevel": "Multiwell/Geometry/Sublevels",
    "Multiwell.Spectral.Interfaces.finite_local_minima": "Multiwell/Spectral/Interfaces/Sublevels",
    "Multiwell.Spectral.Interfaces.sublevel_component_minimum":
        "Multiwell/Spectral/Interfaces/Sublevels",
    "Multiwell.Spectral.Point": "Multiwell/Spectral/Foundations/Carriers",
}
RESET_IMPORTS = ("public import Lean", "import all Lean.Meta.Match.Match")
RESET_OPENS = "open Lean.Meta (auxLemmasExt)\nopen Lean.Meta.Match (matcherExt)"
RESET = "run_cmd Lean.modifyEnv fun env => matcherExt.setState (auxLemmasExt.setState env {}) {}"
LINE_WIDTH = 100
MODULE_DOC = """/-!
The reset line clears Lean's per-file auxiliary-proof and matcher caches so each copied
declaration elaborates as it does in its library file. It changes no statement.
-/"""
PROOF_MARKER = "\n  -- FROZEN_ANCHOR_PROOF_BEGIN"
IMPORT = re.compile(r"^(?:public )?import (\S+)$", re.M)


@dataclass(frozen=True)
class Declaration:
    path: Path
    kind: str
    frozen: bool = True

    @property
    def module(self):
        return ".".join(self.path.with_suffix("").parts)


@dataclass(frozen=True)
class GeneratedChallenge:
    text: str
    resets: set[int]
    holes: set[tuple[int, int]]
    copied_ranges: list[tuple[int, int]]


def source(path):
    # Decode directly so line ending changes cannot disappear in a byte comparison.
    return (ROOT / path).read_bytes().decode("utf-8")


def module_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


@cache
def lake_library():
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    extension = "dylib" if sys.platform == "darwin" else "so"
    return Path(prefix) / "lib" / "lean" / f"libLake_shared.{extension}"


def declarations():
    checker = runpy.run_path(str(ROOT / "scripts/check_frozen_anchors.py"))
    data = checker["load_manifest"](ROOT / "formalization/manifest.json")
    guard = checker["Guard"](ROOT)
    guard.check_manifest(data)
    if guard.errors:
        raise ValueError("\n".join(guard.errors))
    result = {
        anchor["export"]: Declaration(Path(anchor["path"]), anchor["kind"])
        for anchor in data["anchors"]
    }
    for name, path in SUPPORT_PATHS.items():
        kind = "definition" if name.endswith(".Point") else "theorem"
        result[f"{PREFIX}.{name}"] = Declaration(Path(f"{PREFIX}/{path}.lean"), kind, False)
    return result


def source_offsets(text, location):
    lines = text.split("\n")

    def offset(line, column):
        if not 1 <= line <= len(lines) or column > len(lines[line - 1]):
            raise ValueError(f"compiler range {location} falls outside its source")
        return sum(len(previous) + 1 for previous in lines[:line - 1]) + column

    start_line, start_col, end_line, end_col = map(int, location.split(","))
    return offset(start_line, start_col), offset(end_line, end_col)


def payload(name, decl, location):
    text = source(decl.path)
    if location == "-":
        raise ValueError(f"{decl.path}: missing compiler range for {name}")
    start, stop = source_offsets(text, location)
    namespace = re.search(r"^namespace (\S+)$", text, re.M)
    if namespace is None:
        raise ValueError(f"{decl.path}: missing namespace")
    context = (namespace[1], tuple(line for line in text[:namespace.start()].splitlines()
                                    if line.startswith("open ")))
    if decl.frozen:
        end = text.index("\nend " + namespace[1], namespace.end())
        if not namespace.end() <= start < stop <= end:
            raise ValueError(f"{decl.path}: compiler range falls outside the frozen declaration")
        body = text[namespace.end():end].strip("\n")
        if decl.kind == "theorem":
            body, marker, _ = body.partition(PROOF_MARKER)
            if not marker or not body.endswith(":="):
                raise ValueError(f"{decl.path}: missing frozen proof separator")
    else:
        # The supporting modules have multiple declarations. The compiler marks the relevant
        # command, and the adjacent original docstring is preserved even if excluded by Lean.
        body = text[start:stop]
        keyword = "theorem" if decl.kind == "theorem" else "abbrev"
        match = re.search(rf"^{keyword} {re.escape(name.rsplit('.', 1)[1])}\b", body, re.M)
        if match is None:
            raise ValueError(f"{decl.path}: missing {name}")
        declaration_start = start + match.start()
        start = text.rindex("/--", 0, declaration_start)
        if text[text.index("-/", start) + 2:declaration_start].strip():
            raise ValueError(f"{decl.path}: missing adjacent docstring for {name}")
        body = text[start:stop]
        if decl.kind == "theorem" and not body.endswith(":="):
            raise ValueError(f"{decl.path}: missing compiler-checked proof separator for {name}")
    return context, body


def frozen_imports(decl, by_module):
    if not decl.frozen:
        return []
    return [by_module[imp] for imp in IMPORT.findall(source(decl.path)) if imp in by_module]


def kernel_dependencies(heads, index, by_module):
    # Source imports also supply notation and other elaboration dependencies. Seed the
    # kernel traversal with their declarations so we inspect their definition bodies too.
    sources = set()
    todo = list(heads)
    while todo:
        name = todo.pop()
        if name not in sources:
            sources.add(name)
            todo.extend(frozen_imports(index[name], by_module))
    targets = sorted(name for name, decl in index.items() if decl.kind == "theorem")
    # Only the entry's roots are in the initial walk. Registered theorem dependencies
    # are treated as holes iff reached.
    command = ["nice", "-n", "5", "lake", "env", "lean", f"--load-dynlib={lake_library()}", "--run",
               "scripts/palomar/Closure.lean", *(index[name].module for name in heads),
               "--", *targets, "--", *sorted(sources)]
    result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise ValueError(f"Lean closure probe failed:\n{result.stdout}")
    records = {}
    for line in result.stdout.splitlines():
        constant, module, location, *refs = line.split("\t")
        records[constant] = module, location, refs

    owners = {}
    for constant, (module, _, _) in records.items():
        name = constant
        while name not in index and "." in name:
            name = name.rsplit(".", 1)[0]
        if name not in index or index[name].module != module:
            raise ValueError(f"unmapped kernel declaration {constant} in {module}")
        owners[constant] = name
    dependencies = {owner: set() for owner in owners.values()}
    for constant, (_, _, refs) in records.items():
        dependencies[owners[constant]].update(owners[ref] for ref in refs)
    return dependencies, {name: records[name][1] for name in dependencies}


def select(heads, index):
    by_module = {decl.module: name for name, decl in index.items() if decl.frozen}
    kernel, locations = kernel_dependencies(heads, index, by_module)
    ordered, imports = {}, set()
    visiting = set()

    def visit(name):
        if name in ordered:
            return
        if name in visiting:
            raise ValueError(f"cyclic source dependency at {name}")
        visiting.add(name)
        decl = index[name]
        for dep in frozen_imports(decl, by_module):
            visit(dep)
        for dep in sorted(kernel[name] - {name}):
            visit(dep)
        for module in IMPORT.findall(source(decl.path)):
            if module.partition(".")[0] in {"Mathlib", "TauCeti"}:
                imports.add(module)
            elif module.partition(".")[0] != PREFIX:
                raise ValueError(f"unexpected source import {module} in {decl.path}")
        ordered[name] = payload(name, decl, locations[name])
        visiting.remove(name)

    for name in heads:
        visit(name)
    if "Mathlib" in imports:
        imports = {m for m in imports if not m.startswith("Mathlib.")}
    return ordered, sorted(imports)


def proof_hole(statement):
    inline = " by sorry"
    if len(statement.rsplit("\n", 1)[-1]) + len(inline) <= LINE_WIDTH:
        return inline
    return " by\n  sorry"


def generate(slug, index, *, verbose=False):
    entry, roots = ENTRIES[slug]
    heads = [f"{PREFIX}.{name}" for name in roots]
    ordered, imports = select(heads, index)
    supports = sorted(name for name in ordered if index[name].kind == "theorem" and name not in heads)
    theorems = heads + supports
    copyright_header = source(index[heads[0]].path).split("\n-/\n", 1)[0] + "\n-/"
    challenge = f"{CHALLENGE}.{entry}"
    solution = f"{SOLUTION}.{entry}"
    import_lines = (*RESET_IMPORTS, *(f"public import {module}" for module in imports))
    chunks = [copyright_header, "module", "\n".join(import_lines), MODULE_DOC,
              "set_option autoImplicit false\nset_option relaxedAutoImplicit false\n"
              "set_option maxSynthPendingDepth 3", "@[expose] public noncomputable section",
              RESET_OPENS]
    offset = sum(len(chunk) + 2 for chunk in chunks)
    resets, holes, copied_ranges = set(), set(), []
    previous = None
    for name, (context, body) in ordered.items():
        namespace, opens = context
        if context != previous:
            if previous is not None:
                chunks.append(f"end {previous[0]}\nend")
                offset += len(chunks[-1]) + 2
            chunks.append("\n".join(("section", *opens, f"namespace {namespace}")))
            offset += len(chunks[-1]) + 2
            previous = context
        hole = proof_hole(body) if name in theorems else ""
        resets.add(offset)
        start = offset + len(RESET) + 1
        end = start + len(body)
        copied_ranges.append((start, end))
        if hole:
            holes.add((end + len(hole) - len("sorry"), end + len(hole)))
        chunks.append(f"{RESET}\n{body}{hole}")
        offset += len(chunks[-1]) + 2
    chunks.extend((f"end {previous[0]}\nend", "end"))
    content = "\n\n".join(chunks) + "\n"
    if content.count("\n") > 1000 or len(content.encode("utf-8")) > 102400:
        raise ValueError(f"{challenge}: exceeds the Challenge size limit")
    for line_no, line in enumerate(content.split("\n"), 1):
        if len(line) > LINE_WIDTH:
            raise ValueError(f"{challenge}:{line_no}: {len(line)} columns: {line}")
    imports_in_output = [line for line in content.split("\n") if re.match(
        r"^(?:public )?(?:meta )?import\b", line)]
    imported_modules = [line.split()[-1] for line in imports_in_output]
    if imports_in_output != list(import_lines) or any(
        module.partition(".")[0] not in {"Lean", "Mathlib", "TauCeti"}
        or (ROOT / module_path(module)).exists() for module in imported_modules
    ):
        raise ValueError(f"{challenge}: unexpected import")
    solution_imports = list(dict.fromkeys(index[name].module for name in theorems))
    solution_text = "\n\n".join((copyright_header, "module", "\n".join(
        f"public import {module}" for module in solution_imports))) + "\n"
    config_path = Path("palomar") / slug / "comparator.json"
    config = {
        "challenge_module": challenge,
        "solution_module": solution,
        "theorem_names": theorems,
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "definition_names": [],
    }
    artifacts = {module_path(challenge): content, module_path(solution): solution_text,
                 config_path: json.dumps(config, indent=2) + "\n"}
    if verbose:
        print(f"{slug}: {content.count(chr(10))} lines, {len(content.encode('utf-8'))} bytes; "
              f"supports: {', '.join(supports) or 'none'}", flush=True)
    return artifacts, GeneratedChallenge(content, resets, holes, copied_ranges)


def check_library_ownership(slugs, *, verbose):
    modules = [f"{root}.{ENTRIES[slug][0]}" for slug in slugs for root in (CHALLENGE, SOLUTION)]
    result = subprocess.run(
        ["nice", "-n", "5", "lean", f"--load-dynlib={lake_library()}", "--run",
         "scripts/palomar/Ownership.lean", *modules],
        cwd=ROOT, capture_output=True, text=True)
    if result.returncode:
        raise ValueError(f"Lake ownership probe failed:\n{result.stdout}{result.stderr}")
    if verbose:
        print(result.stdout, end="", flush=True)


def check(entry=None, *, verbose=False):
    """Regenerate, byte-compare, and return source ranges only for verified Challenges."""
    index = declarations()
    challenges, configs = {}, set()
    slugs = [entry] if entry else ENTRIES
    for slug in slugs:
        artifacts, challenge = generate(slug, index, verbose=verbose)
        for path, expected in artifacts.items():
            target = ROOT / path
            if not target.is_file() or target.read_bytes() != expected.encode("utf-8"):
                raise ValueError(f"{path}: stale or missing; run generate.py --write")
            if path.name == "comparator.json":
                configs.add(target)
        challenges[ROOT / module_path(f"{CHALLENGE}.{ENTRIES[slug][0]}")] = challenge
    if not entry:
        config_paths = set()
        for base, directories, filenames in os.walk(ROOT):
            directories[:] = [name for name in directories if name not in {".git", ".lake"}]
            if "comparator.json" in filenames:
                config_paths.add(Path(base) / "comparator.json")
        if config_paths != configs:
            raise ValueError("unexpected Palomar comparator.json inventory")
    check_library_ownership(slugs, verbose=verbose)
    return challenges


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--write", action="store_true")
    modes.add_argument("--check", action="store_true")
    parser.add_argument("--entry", choices=ENTRIES, help="process only one entry")
    args = parser.parse_args()
    if args.check:
        check(args.entry, verbose=True)
        return
    index = declarations()
    slugs = [args.entry] if args.entry else ENTRIES
    generated = [generate(slug, index, verbose=True)[0] for slug in slugs]
    for artifacts in generated:
        for path, text in artifacts.items():
            target = ROOT / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(text.encode("utf-8"))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
