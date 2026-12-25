"""Bind a guard run to unchanged source, environment and guard inputs."""
from common import digest, files


def fingerprint(root):
    paths = set(files(root, '.lean'))
    paths.update(files(root, 'comparator.json'))
    paths.update(root / name for name in (
        'lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
        'formalization/environment.json', 'formalization/manifest.json',
        'scripts/check_frozen_anchors.py'))
    for suffix in ('.py', '.sh', '.json', '.lean.txt'):
        paths.update(files(root / 'scripts/guards', suffix))
    paths.update(files(root / 'scripts/palomar', '.py'))
    return {str(p.relative_to(root)): digest(p) for p in paths}
