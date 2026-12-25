#!/usr/bin/env python3
"""Run every guard layer and the mutation suite. No Git use; no dependency builds."""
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
    selection.add_argument('--no-modules', action='store_true')
    parser.add_argument('--built', action='store_true', help='replay verified Lake artifacts')
    parser.add_argument('--recompile-file', action='append', default=[],
                        help='with --built, compile this selected Lean path privately before replay')
    args = parser.parse_args()
    if args.recompile_file and not args.built:
        parser.error('--recompile-file requires --built')
    root = args.root.resolve()
    try:
        if args.snapshot_out and args.snapshot_out.resolve().is_relative_to(root):
            raise ValueError('snapshot output must be outside the project tree')
        initial = fingerprint(root)
        # The frozen-anchor entry point invokes the generator check before granting
        # any Challenge exception. Run it before the other layers and replay.
        print(checked([sys.executable, str(root / 'scripts/check_frozen_anchors.py'),
                       '--root', str(root), '--manifest', str(root / 'formalization/manifest.json')],
                      'FROZEN-ANCHOR GUARD OK', cwd=root), end='', flush=True)
        for layer in ['modules', 'lint', 'isolation', 'replay']:
            command = [sys.executable, str(HERE / 'guard.py'), layer, '--root', str(root)]
            if layer == 'replay':
                if args.no_modules:
                    command.append('--no-modules')
                if args.built:
                    command.append('--built')
                if args.all:
                    command.append('--all')
                if args.baseline:
                    command += ['--baseline', str(args.baseline.resolve())]
                for path in args.changed_file or []:
                    command += ['--changed-file', path]
                for path in args.recompile_file:
                    command += ['--recompile-file', path]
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
        print(f'GUARDS FAILED: {exc}', file=sys.stderr)
        return 1
    print('GUARDS OK', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
