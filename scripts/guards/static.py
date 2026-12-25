"""Static guard layers. No tracked-only inventory, no Git subprocesses."""
from __future__ import annotations

import json
import re
import lake_config
from pathlib import Path

from common import files, frozen_checker, mask, module_checker

# Match tokens anywhere, including after `open ... in` and under attributes.
FORBIDDEN = re.compile(
    r'\b(?:elab|elab_rules|macro|macro_rules|syntax|run_cmd|run_elab|run_meta|run_tac|'
    r'by_elab|addDecl|axiom|constant|native_decide|sorryAx)\b|'
    r'\bset_option\s+debug\s*\.|'
    r'(?:@\[|\battribute\s*\[)[^\]]*\b(?:command_elab|term_elab|tactic|macro)\b',
    re.MULTILINE)
PLACEHOLDER = re.compile(r'\b(?:sorry|admit)\b')
IMPORT = re.compile(
    r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?'
    r'([\w.\u00ab\u00bb]+(?:[ \t]+[\w.\u00ab\u00bb]+)*)[ \t]*$')


def manifest(root):
    return frozen_checker(root).load_manifest(root / 'formalization/manifest.json')


def frozen(root):
    guard = frozen_checker(root).Guard(root)
    data = manifest(root)
    guard.check(data)
    if guard.errors:
        raise ValueError('\n'.join(guard.errors))
    owned = [a['path'] for a in data['anchors']]
    actual = {str(p.relative_to(root)) for p in files(root / 'EyringKramer/Frozen', '.lean')}
    if set(owned) != actual or len(owned) != len(set(owned)):
        raise ValueError('frozen files must have exactly one manifest owner')
    return guard


def lint(root: Path):
    guard = frozen(root)  # exceptions are usable only after exact identity validation
    challenges, solutions = guard.comparator_modules
    challenge_names = {guard.module_name(path) for path in challenges}
    count = 0
    for path in files(root, '.lean'):
        text = guard.read_utf8(path)
        code = mask(text)
        challenge = guard.challenge_exceptions(path, text)
        guard.check_comparator_imports(path, text, code, challenge is not None, path in solutions,
                                       challenge_names)
        allowed_sorry = guard.allowed_sorry.get(path, set())
        if challenge is not None:
            allowed_sorry = allowed_sorry | challenge.holes
        allowed_resets = challenge.resets if challenge is not None else set()
        errors = []
        if path != root / 'scripts/guards/KernelReplay.lean':
            for match in re.finditer(r'\b(?:unsafe|partial)\b', code):
                errors.append((match.start(), match[0]))
        for match in FORBIDDEN.finditer(code):
            if match[0] != 'run_cmd' or match.start() not in allowed_resets:
                errors.append((match.start(), match[0]))
        for match in PLACEHOLDER.finditer(code):
            allowed = match[0] == 'sorry' and match.span() in allowed_sorry
            if not allowed:
                errors.append((match.start(), match[0]))
        if errors:
            raise ValueError('\n'.join(
                f'{path.relative_to(root)}:{code.count(chr(10), 0, pos) + 1}: '
                f'forbidden construct {token!r}' for pos, token in errors))
        count += 1
    if guard.errors:
        raise ValueError('\n'.join(guard.errors))
    return f'{count} files; exact draft/Challenge exceptions only'


def modules(root: Path):
    checker = module_checker(root)
    guard = frozen_checker(root).Guard(root)
    _ = guard.comparator_config
    errors, warnings = guard.errors, []
    sources, configs = files(root, '.lean'), files(root, 'comparator.json')
    for path in sources:
        checker.check_file(root, path, checker.MAX_LINES, errors)
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if len(line) > 100:
                errors.append(f'{path.relative_to(root)}:{number}: line exceeds 100 characters')
    for config in configs:
        checker.check_comparator(root, config, errors, warnings)
    if errors:
        raise ValueError('\n'.join(errors))
    for warning in warnings:
        print(f'warning: {warning}')
    return f'{len(sources)} Lean files, {len(configs)} comparator configurations (Git-free adapter)'


def inventory(root: Path):
    if (root / 'lakefile.lean').exists():
        raise ValueError('lakefile.lean requires guard review; only the pinned TOML profile is supported')
    config = lake_config.loads((root / 'lakefile.toml').read_text())
    libs = config.get('lean_lib', [])
    if not libs:
        raise ValueError('lakefile.toml: no lean_lib entries')
    policy = json.loads((root / 'scripts/guards/isolation.json').read_text())
    if set(policy) != {'schema_version', 'libraries'} or policy['schema_version'] != 1:
        raise ValueError('isolation policy: invalid schema')
    names = {lib['name'] for lib in libs}
    if names != set(policy['libraries']):
        raise ValueError('lean_lib set changed: review isolation allow-list; '
                         f'lakefile={sorted(names)}, policy={sorted(policy["libraries"])}')
    roots = {}
    for lib in libs:
        if lib.get('srcDir', '.') != '.':
            raise ValueError('non-default srcDir requires isolation guard review')
        for name in lib.get('roots', [lib['name']]):
            if name in roots:
                raise ValueError(f'overlapping library root: {name}')
            roots[name] = lib['name']
    for lib, permitted in policy['libraries'].items():
        if (not isinstance(permitted, list) or lib not in permitted or
                not set(permitted) <= names):
            raise ValueError(f'invalid library allow-list: {lib}')
    project, owners = {}, {}
    for path in files(root, '.lean'):
        # Tool drivers are checked by lint/modules but are not library modules.
        if path.is_relative_to(root / 'scripts') or path.name == 'lakefile.lean':
            continue
        name = '.'.join(path.relative_to(root).with_suffix('').parts)
        matching = [r for r in roots if name == r or name.startswith(r + '.')]
        if not matching:
            raise ValueError(f'Lean source is outside the lakefile library roots: {path}')
        owner = roots[max(matching, key=len)]
        project[name], owners[name] = path, owner
    return project, owners, policy['libraries']


def imports(path: Path):
    code = mask(path.read_text())
    names = set()
    for match in IMPORT.finditer(code):
        names.update(match[1].split())
    # Reject import forms outside this parser's supported grammar rather than ignore edges.
    leftover = IMPORT.sub('', code)
    if re.search(r'\bimport\b', leftover):
        raise ValueError(f'unsupported import syntax: {path}')
    return names


def graph(root: Path):
    project, owners, policy = inventory(root)
    return project, owners, policy, {m: imports(p) for m, p in project.items()}


def check_challenge_imports(root: Path):
    guard = frozen_checker(root).Guard(root)
    challenges, solutions = guard.comparator_modules
    names = {guard.module_name(path) for path in challenges}
    for path in files(root, '.lean'):
        text = guard.read_utf8(path)
        challenge = guard.challenge_exceptions(path, text)
        guard.check_comparator_imports(path, text, mask(text), challenge is not None,
                                       path in solutions, names)
    if guard.errors:
        raise ValueError('\n'.join(guard.errors))


def isolation(root: Path):
    check_challenge_imports(root)
    project, owners, policy, edges = graph(root)
    # External imports must resolve only in the pinned dependency cache or toolchain.
    from replay import external_paths, toolchain
    packages = json.loads((root / 'lake-manifest.json').read_text())
    sources = [root / packages['packagesDir'] / p['name'] for p in packages['packages']]
    search = [*external_paths(root), toolchain(root)[1]]
    errors = []
    for module, dependencies in edges.items():
        for dependency in dependencies - set(project):
            rel = dependency.replace('.', '/') + '.olean'
            if (not any((directory / rel).is_file() for directory in search) and
                    not any((directory / rel.replace('.olean', '.lean')).is_file()
                            for directory in sources)):
                errors.append(f'unresolved/unapproved import: {module} -> {dependency}')
    for start in project:
        todo = [(start, [start])]
        seen = set()
        while todo:
            current, route = todo.pop()
            if current in seen:
                continue
            seen.add(current)
            if current in owners:
                if owners[current] not in policy[owners[start]]:
                    errors.append('library isolation: ' + ' -> '.join(route))
                todo.extend((imp, route + [imp]) for imp in edges[current])
    anchors = manifest(root)['anchors']
    drafts = [a for a in anchors if a['kind'] == 'theorem' and a['state'] == 'DRAFT_SORRY']
    # Source graph quarantine, independent of the frozen checker's line-oriented import parser.
    for anchor in (a for a in anchors if a['kind'] == 'theorem'):
        target = anchor['path'][:-5].replace('/', '.')
        provider = anchor['implementation']['module']
        for start in project:
            reachable, todo = set(), [start]
            while todo:
                current = todo.pop()
                if current in reachable:
                    continue
                reachable.add(current)
                todo.extend(i for i in edges.get(current, ()) if i in project)
            if start == provider and target in reachable:
                errors.append(f'provider reverse-imports its anchor: {start} -> {target}')
            if anchor['state'] != 'DRAFT_SORRY':
                continue
            allow = {target} | {p[:-5].replace('/', '.')
                                  for paths in anchor['draft_allowlist'].values() for p in paths}
            if target in reachable and start not in allow:
                errors.append(f'draft anchor quarantine: {start} -> {target}')
            if provider in reachable and start not in {provider, target}:
                errors.append(f'draft provider quarantine: {start} -> {provider}')
    if errors:
        raise ValueError('\n'.join(errors))
    scope = f'{len(drafts)} draft anchors/providers' if drafts else 'VACUOUS: 0 draft anchors'
    return f'{len(project)} project modules; transitive allow-list; {scope}; all provider cycles checked'
