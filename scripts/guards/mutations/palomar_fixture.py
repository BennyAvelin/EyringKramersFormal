"""Use the real renderer and byte checker with two small library theorems."""

import os
import runpy
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PROOFS = Path("EyringKramer/ComparatorProofs.lean")
CONFIG = Path("palomar/probe/comparator.json")
CHALLENGE = Path("RegistryEntries/Challenge/UnusualChallengeName.lean")
SOLUTION = Path("RegistryEntries/Solution/UnusualChallengeName.lean")
MODULE_DOC = None


def fixture_generator(root, module_doc):
    generator = runpy.run_path(str(root / "scripts/palomar/generator_impl.py"))
    declaration = generator["Declaration"](PROOFS, "theorem", frozen=False)
    index = {f"EyringKramer.{name}": declaration for name in ("test", "support")}

    def select(_heads, _index):
        body = (root / PROOFS).read_text().splitlines()
        ordered = {}
        for name in ("support", "test"):
            start = next(i for i, line in enumerate(body, 1) if line.startswith(f"theorem {name} "))
            stop = body[start - 1].removesuffix(" by")
            location = f"{start},0,{start},{len(stop)}"
            export = f"EyringKramer.{name}"
            ordered[export] = generator["payload"](export, declaration, location)
        return ordered, []

    state = generator["check"].__globals__
    state.update(ENTRIES={"probe": ("UnusualChallengeName", ("test",))},
                 declarations=lambda: index, select=select,
                 check_library_ownership=lambda *args, **kwargs: None)
    if module_doc is not None:
        state["MODULE_DOC"] = module_doc
    return generator, index


def check():
    root = Path(__file__).resolve().parents[2]
    generator, _ = fixture_generator(root, MODULE_DOC)
    return generator["check"]()


def install(root, source, *, module_doc=None):
    generator_path = root / "scripts/palomar"
    generator_path.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source / "scripts/palomar/generate.py", generator_path / "generator_impl.py")
    wrapper = Path(__file__).read_text()
    (generator_path / "generate.py").write_text(
        wrapper.replace("MODULE_DOC = None", f"MODULE_DOC = {module_doc!r}", 1))
    proofs = root / PROOFS
    proofs.parent.mkdir(parents=True, exist_ok=True)
    binder = "long_binder_name_for_a_support_theorem_whose_proof_hole_wraps"
    proofs.write_text(
        "/-\nFixture\n-/\nmodule\n@[expose] public section\nnamespace EyringKramer\n"
        "/-- Copied documentation with `{braces}`. -/\n"
        f"theorem support ({binder} : True) : True := by\n"
        "  trivial\n\n"
        "/-- Another original docstring. -/\ntheorem test : True := by\n"
        "  trivial\nend EyringKramer\nend\n")
    generator, index = fixture_generator(root, module_doc)
    artifacts, _ = generator["generate"]("probe", index)
    for path, text in artifacts.items():
        target = root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)


def reject_support_helper(source):
    """Rebuild the real supporting module with its proof moved under a where helper."""
    relative = Path("EyringKramer/Multiwell/Spectral/Interfaces/Sublevels.lean")
    theorem = "EyringKramer.Multiwell.Spectral.Interfaces.finite_local_minima"
    with tempfile.TemporaryDirectory(prefix="registry-support-mutation-") as directory:
        root = Path(directory)
        shutil.copytree(source / "EyringKramer", root / "EyringKramer")
        for path in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                     "formalization/manifest.json", "scripts/check_frozen_anchors.py",
                     "scripts/palomar/generate.py", "scripts/palomar/Closure.lean"):
            target = root / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / path, target)
        artifacts = root / ".lake/build/lib/lean"
        shutil.copytree(source / ".lake/build/lib/lean", artifacts, copy_function=os.symlink)
        (root / ".lake/packages").symlink_to((source / ".lake/packages").resolve())
        olean = (artifacts / relative).with_suffix(".olean")
        for file in olean.parent.glob(olean.stem + ".*"):
            file.unlink()

        support = root / relative
        text = support.read_text()
        start = text.index("theorem finite_local_minima ")
        separator = text.index(" := by\n", start)
        proof = separator + len(" := by\n")
        end = text.index("\nend EyringKramer", proof)
        body = text[proof:end].rstrip().replace(" using htrace", "\n      using htrace")
        indented = "\n".join("  " + line if line else "" for line in body.splitlines())
        support.write_text(text[:separator] + " :=\n  result where\n"
                           "  result : Set.Finite {x | IsLocalMin U.U x} := by\n"
                           + indented + "\n\n" + text[end:])
        subprocess.run(["nice", "-n", "5", "lake", "env", "lean", "-DautoImplicit=false",
                        "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
                        "-o", str(olean), str(relative)], cwd=root, check=True)
        result = subprocess.run([sys.executable, "-B", "scripts/palomar/generate.py",
                                 "--write", "--entry", "global-comparison"],
                                cwd=root, capture_output=True, text=True)
        diagnostic = f"unsupported proof layout for {theorem}"
        if result.returncode == 0 or diagnostic not in result.stdout + result.stderr:
            raise ValueError(f"support proof mutation: expected {diagnostic}\n"
                             f"{result.stdout}{result.stderr}")
        return diagnostic
