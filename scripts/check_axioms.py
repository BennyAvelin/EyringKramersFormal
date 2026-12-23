#!/usr/bin/env python3
"""Check the axioms of every theorem in the manifest after building the library."""

from contextlib import suppress
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile

from check_frozen_anchors import Guard, load_manifest

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROBE_TIMEOUT_SECONDS = 120
IDENTIFIER = r"[^\W\d][\w']*"


def manifest_theorems(root):
    manifest = load_manifest(root / "formalization/manifest.json")
    guard = Guard(root)
    anchors = guard.check_manifest(manifest)
    if guard.errors:
        raise ValueError("\n".join(guard.errors))

    theorems = []
    for anchor, _, _ in anchors:
        if anchor["kind"] != "theorem":
            continue
        path, name = anchor["path"], anchor["export"]
        if not re.fullmatch(rf"{IDENTIFIER}(/{IDENTIFIER})*\.lean", path):
            raise ValueError(f"invalid theorem path {path!r}")
        theorems.append((path.removesuffix(".lean").replace("/", "."), name))
    if not theorems:
        raise ValueError("no theorems found in the manifest")
    return theorems


def parse_report(name, output):
    report = output.decode("utf-8")
    if any(not char.isprintable() and char not in "\n\t" for char in report):
        raise ValueError("probe output contains a control or nonprinting character")
    report = report.strip(" \t\n")
    if report == f"'{name}' does not depend on any axioms":
        return []

    prefix = f"'{name}' depends on axioms:"
    if not report.startswith(prefix):
        raise ValueError("expected an axiom report for this declaration")
    axiom_list = re.fullmatch(r"[ \t\n]+\[([^\[\]]*)\]", report[len(prefix):])
    if axiom_list is None:
        raise ValueError("expected exactly one axiom list")
    axioms = [axiom.strip(" \t\n") for axiom in axiom_list[1].split(",")]
    if not all(axioms):
        raise ValueError("empty axiom list or list entry")
    if len(axioms) != len(set(axioms)):
        raise ValueError("duplicate axiom in list")
    if not ALLOWED_AXIOMS.issuperset(axioms):
        raise ValueError("invalid or unallowed axiom")
    return axioms


def check_probe(root, probe, name):
    output = b""
    try:
        # Lake starts Lean as a child. Stop the entire process group on timeout.
        with subprocess.Popen(
            ["lake", "env", "lean", str(probe)],
            cwd=root,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        ) as process:
            try:
                output, _ = process.communicate(timeout=PROBE_TIMEOUT_SECONDS)
            except subprocess.TimeoutExpired as error:
                output = error.output or b""
                with suppress(ProcessLookupError):
                    os.killpg(process.pid, signal.SIGKILL)
                message = f"probe timed out after {PROBE_TIMEOUT_SECONDS} seconds"
                raise ValueError(message) from error
            if process.returncode:
                raise ValueError(f"probe exited with status {process.returncode}")
        axioms = parse_report(name, output)
    except (OSError, ValueError) as error:
        print(f"FAIL {name}: {ascii(str(error))}. Output: {output!r}", file=sys.stderr)
        return False
    print(f"{name}: [{', '.join(axioms)}]")
    return True


def main():
    root = Path(__file__).resolve().parents[1]
    try:
        theorems = manifest_theorems(root)
        passed = 0
        with tempfile.TemporaryDirectory() as work:
            probe = Path(work) / "probe.lean"
            for module, name in theorems:
                probe.write_text(f"import {module}\n#print axioms {name}\n", encoding="utf-8")
                passed += check_probe(root, probe, name)
    except (OSError, ValueError, RecursionError) as error:
        print(f"FAIL: {ascii(str(error))}", file=sys.stderr)
        return 1
    if passed != len(theorems):
        return 1
    print("AXIOMS OK", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
