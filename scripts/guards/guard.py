#!/usr/bin/env python3
"""One layer per subprocess, with exact success markers and nonzero failures."""
import argparse
import sys
from pathlib import Path

from common import ROOT
import static
from replay import replay, selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('layer', choices=['lint', 'isolation', 'modules', 'frozen', 'replay'])
    parser.add_argument('--root', type=Path, default=ROOT)
    parser.add_argument('--all', action='store_true')
    parser.add_argument('--baseline', type=Path)
    parser.add_argument('--changed-file', action='append')
    parser.add_argument('--no-modules', action='store_true')
    parser.add_argument('--built', action='store_true', help='replay verified Lake artifacts')
    parser.add_argument('--recompile-file', action='append', default=[],
                        help='with --built, compile this selected Lean path privately before replay')
    args = parser.parse_args()
    if args.recompile_file and (not args.built or args.layer != 'replay'):
        parser.error('--recompile-file requires replay with --built')
    root = args.root.resolve()
    marker = args.layer.upper() + ' OK'
    try:
        if args.layer == 'replay':
            targets, mode = selected(root, all_modules=args.all, baseline=args.baseline,
                                     changed=[] if args.no_modules else args.changed_file)
            recompile = selected(root, changed=args.recompile_file)[0] if args.recompile_file else []
            print(f'Replay selection: {mode}; {len(targets)} modules', flush=True)
            replay(root, targets, built=args.built, recompile=recompile)
        else:
            info = getattr(static, args.layer)(root)
            if info is not None and not isinstance(info, str):
                info = 'exact manifest identity and quarantine'
            print(info or 'exact manifest identity and quarantine', flush=True)
    except Exception as exc:
        print(f'{args.layer.upper()} FAILED: {exc}', file=sys.stderr, flush=True)
        return 1
    print(marker, flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
