#!/usr/bin/env python3
"""Run every landing gate and mutation suite. No Git use; no dependency builds."""
import argparse
import json
import sys
from pathlib import Path

from common import HERE, ROOT, checked
from replay import snapshot
from inputs import fingerprint


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=ROOT)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument('--all', action='store_true', help='replay every project module')
    selection.add_argument('--baseline', type=Path, help='trusted content baseline JSON')
    selection.add_argument('--changed-file', action='append', help='complete changed Lean path list')
    parser.add_argument('--snapshot-out', type=Path, help='write baseline after every gate passes')
    args = parser.parse_args()
    root = args.root.resolve()
    try:
        if args.snapshot_out and args.snapshot_out.resolve().is_relative_to(root):
            raise ValueError('snapshot output must be outside the project tree')
        initial = fingerprint(root)
        # Invoke the existing frozen-anchor entry point as well as adapter-based checks.
        print(checked([sys.executable, str(root / 'scripts/check_frozen_anchors.py'),
                       '--root', str(root), '--manifest', str(root / 'formalization/manifest.json')],
                      'FROZEN-ANCHOR GUARD OK', cwd=root), end='', flush=True)
        for layer in ['modules', 'lint', 'isolation', 'replay']:
            command = [sys.executable, str(HERE / 'guard.py'), layer, '--root', str(root)]
            if layer == 'replay':
                if args.all:
                    command.append('--all')
                if args.baseline:
                    command += ['--baseline', str(args.baseline.resolve())]
                for path in args.changed_file or []:
                    command += ['--changed-file', path]
            # Stream build/replay progress while still enforcing status AND final marker.
            if layer == 'replay':
                import subprocess
                result = subprocess.Popen(command, cwd=root, text=True, stdout=subprocess.PIPE,
                                          stderr=subprocess.STDOUT)
                lines = []
                for line in result.stdout:
                    print(line, end='', flush=True)
                    lines.append(line.rstrip('\n'))
                if result.wait() != 0 or 'REPLAY OK' not in lines:
                    raise ValueError('replay subprocess failed or omitted success marker')
            else:
                print(checked(command, layer.upper() + ' OK', cwd=root), end='', flush=True)
        print(checked([sys.executable, str(HERE / 'mutations/run.py'), '--root', str(root)],
                      'MUTATIONS OK', cwd=root), end='', flush=True)
        if fingerprint(root) != initial:
            raise ValueError('source/environment/guard inputs changed during validation; rerun')
        if args.snapshot_out:
            args.snapshot_out.write_text(json.dumps(snapshot(root), indent=2) + '\n')
    except Exception as exc:
        print(f'LANDING-GUARDS FAILED: {exc}', file=sys.stderr)
        return 1
    print('LANDING-GUARDS OK', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
