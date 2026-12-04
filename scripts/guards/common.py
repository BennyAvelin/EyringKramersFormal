"""Shared, Git-free file inventory and fail-closed subprocess helpers."""
from __future__ import annotations

import hashlib
import importlib.util
import os
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
EXCLUDED = {'.git', '.lake', '__pycache__'}
# Optional checkout-specific directory names to skip (a JSON list), e.g. local tool directories.
_LOCAL = HERE / 'local_excludes.json'
if _LOCAL.is_file():
    import json as _json
    EXCLUDED |= set(_json.loads(_LOCAL.read_text()))


def files(root: Path, suffix: str) -> list[Path]:
    found = []
    for directory, subdirs, names in os.walk(root, followlinks=False):
        subdirs[:] = sorted(d for d in subdirs if d not in EXCLUDED)
        for directory_name in subdirs:
            if (Path(directory) / directory_name).is_symlink():
                raise ValueError(f'symlinked source directory: {Path(directory) / directory_name}')
        for name in sorted(names):
            if name.endswith(suffix) and (suffix.startswith('.') or name == suffix):
                path = Path(directory) / name
                if path.is_symlink():
                    raise ValueError(f'symlinked source/config: {path}')
                found.append(path)
    return sorted(found)


def load_python(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ValueError(f'cannot load {path}')
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def frozen_checker(root: Path):
    return load_python('frozen_checker', root / 'scripts/check_frozen_anchors.py')


def module_checker(root: Path):
    return load_python('module_checker', root / 'scripts/guards/check_lean_modules.py')


def checked(command: list[str], marker: str, *, cwd: Path, env=None) -> str:
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode != 0 or marker not in result.stdout.splitlines():
        raise ValueError(f'command failed (exit {result.returncode}, expected {marker!r}): '
                         f'{command!r}\n{result.stdout}')
    return result.stdout


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def mask(text: str) -> str:
    """Mask Lean comments, strings and chars; preserve positions and line breaks.

    Raw strings are handled before their contents, so a quote or comment opener
    inside a raw string cannot hide code following it. Interpolation is rejected
    rather than treating executable interpolation holes as string contents.
    """
    out = list(text)
    i, size = 0, len(text)

    def blank(start, stop):
        for j in range(start, stop):
            if out[j] != '\n':
                out[j] = ' '

    while i < size:
        start = i
        if text.startswith('--', i):
            stop = text.find('\n', i)
            i = size if stop < 0 else stop
        elif text.startswith('/-', i):
            depth, i = 1, i + 2
            while depth and i < size:
                if text.startswith('/-', i):
                    depth, i = depth + 1, i + 2
                elif text.startswith('-/', i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth:
                raise ValueError('unterminated block comment')
        elif text.startswith('s!"', i) or text.startswith('m!"', i):
            raise ValueError('interpolated strings require guard review (executable holes)')
        elif (raw := re.match(r'r(#+)"', text[i:])) is not None:
            end = '"' + raw[1]
            stop = text.find(end, i + len(raw[0]))
            if stop < 0:
                raise ValueError('unterminated raw string')
            i = stop + len(end)
        elif text[i] == '"':
            i += 1
            while i < size and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
            if i >= size:
                raise ValueError('unterminated string')
            i += 1
        elif (text[i] == "'" and
              (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?")) and
              (char := re.match(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'",
                                text[i:]))):
            i += len(char[0])
        else:
            i += 1
            continue
        blank(start, i)
    return ''.join(out)
