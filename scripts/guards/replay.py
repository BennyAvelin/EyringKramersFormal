"""Fresh project-only compilation and exact-module kernel replay; dependencies are read-only."""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
import lake_config
from pathlib import Path

from common import ROOT, checked, digest, files, mask
from static import graph


def toolchain(root: Path):
    pin = (root / 'lean-toolchain').read_text().strip()
    envpin = json.loads((root / 'formalization/environment.json').read_text())
    if pin != envpin['lean_toolchain']:
        raise ValueError('toolchain differs from frozen environment')
    tool = Path(os.environ.get('ELAN_HOME', str(Path.home() / '.elan'))) / 'toolchains'
    tool = tool / pin.replace('/', '--').replace(':', '---')
    lean = tool / 'bin/lean'
    if not lean.is_file():
        raise ValueError(f'pinned Lean executable missing: {lean}')
    return lean, tool / 'lib/lean'


def lean_options(root: Path):
    options = lake_config.loads((root / 'lakefile.toml').read_text()).get('leanOptions', {})
    flags = []
    def visit(prefix, data):
        for key, value in data.items():
            name = prefix + key
            if isinstance(value, dict):
                visit(name + '.', value)
            elif isinstance(value, (bool, int, str)):
                text = str(value).lower() if isinstance(value, bool) else str(value)
                flags.append('-D' + name + '=' + text)
            else:
                raise ValueError(f'unsupported Lean option value: {name}')
    visit('', options)
    return flags


def external_paths(root: Path):
    data = json.loads((root / 'lake-manifest.json').read_text())
    pin = json.loads((root / 'formalization/environment.json').read_text())
    packages = data['packages']
    for key in ('mathlib', 'tauceti'):
        name = 'TauCeti' if key == 'tauceti' else key
        if len([p for p in packages if p['name'] == name and p['rev'] == pin[key]]) != 1:
            raise ValueError(f'{name} differs from pinned environment')
    paths = []
    for package in packages:
        if package['type'] != 'git':
            raise ValueError('unreviewed non-pinned/path dependency')
        path = root / data['packagesDir'] / package['name'] / '.lake/build/lib/lean'
        # Some unused packages (e.g. Cli) have no compiled cache. Imports from
        # them still fail resolution below; never build a missing dependency.
        if path.is_dir():
            paths.append(path.resolve())
    # Optional READ-ONLY package-cache roots. Compare their complete Lean source
    # inventory and configuration to the pinned checkout before trusting artifacts.
    for value in filter(None, os.environ.get('EK_GUARD_CACHE_ROOTS', '').split(os.pathsep)):
        cache = Path(value).absolute()
        matches = [p for p in packages if p['name'] == cache.name]
        if len(matches) != 1:
            raise ValueError(f'cache must name a manifest package directory: {cache}')
        canonical = root / data['packagesDir'] / matches[0]['name']
        def identity(directory):
            sources = {str(p.relative_to(directory)): digest(p) for p in files(directory, '.lean')}
            for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
                path = directory / name
                if path.is_file():
                    sources[name] = digest(path)
            return sources
        if identity(cache) != identity(canonical):
            raise ValueError(f'cache sources/configuration differ from pinned package: {cache}')
        compiled = cache / '.lake/build/lib/lean'
        if not compiled.is_dir():
            raise ValueError(f'missing cache build directory: {compiled}')
        # Lean selects the FIRST directory for a module prefix, rather than
        # falling back per file. A supplemental package cache must take priority.
        paths.insert(0, compiled.resolve())
    return paths


def snapshot(root: Path):
    project, _, _, _ = graph(root)
    return {'schema_version': 1, 'modules': {m: digest(p) for m, p in project.items()},
            'configuration': {p: digest(root / p) for p in (
                'lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
                'formalization/manifest.json', 'formalization/environment.json',
                'scripts/guards/isolation.json')}}


def selected(root, *, all_modules=False, baseline=None, changed=None):
    project, _, _, _ = graph(root)
    if all_modules or (baseline is None and changed is None):
        return sorted(project), 'all modules' if all_modules else 'no baseline: full fallback'
    if baseline is not None:
        old, new = json.loads(baseline.read_text()), snapshot(root)
        if set(old) != set(new) or old['schema_version'] != 1:
            raise ValueError('invalid content baseline')
        if old['configuration'] != new['configuration']:
            return sorted(project), 'configuration changed: full fallback'
        # Deletions can affect consumers; the fresh build checks their imports too.
        removed = set(old['modules']) - set(project)
        if removed:
            return sorted(project), 'module deletion: full fallback'
        return [m for m in sorted(project) if old['modules'].get(m) != new['modules'][m]], (
            'content baseline (includes every new/untracked file)')
    names = []
    for item in changed:
        path = (root / item).absolute()
        if not path.is_relative_to(root) or path.suffix != '.lean':
            raise ValueError(f'not a project Lean path: {item}')
        name = '.'.join(path.relative_to(root).with_suffix('').parts)
        if name not in project:
            raise ValueError(f'changed file is missing or not a library module: {item}')
        names.append(name)
    return sorted(set(names)), 'explicit changed-file list (caller supplies complete list)'


def closure_order(targets, project, edges):
    order, seen, pending = [], set(), set()

    def visit(name):
        if name in seen or name not in project:
            return
        if name in pending:
            raise ValueError(f'import cycle: {name}')
        pending.add(name)
        for imp in sorted(edges[name]):
            visit(imp)
        pending.remove(name)
        seen.add(name)
        order.append(name)
    for target in targets:
        visit(target)
    return order


def replay_artifacts(root, targets, search_path, lean, chunk_size):
    env = {**os.environ, 'LEAN_PATH': os.pathsep.join(map(str, search_path)),
           'LEAN_SYSROOT': str(lean.parent.parent)}
    output = ''
    targets = sorted(targets)
    for start in range(0, len(targets), chunk_size):
        chunk = targets[start:start + chunk_size]
        output += checked(['nice', '-n', '5', str(lean), '--run',
                           str(ROOT / 'scripts/guards/KernelReplay.lean'), *chunk],
                          'KERNEL-REPLAY OK', cwd=root, env=env)
    actual = [line.split()[2] for line in output.splitlines() if line.startswith('KERNEL-MODULE OK ')]
    if sorted(actual) != sorted(targets):
        raise ValueError(f'replay target mismatch: requested {targets}, received {actual}')
    print(output, end='', flush=True)


def validate_imports(root, module, source, edges, lean, search_path, env):
    result = subprocess.run([str(lean), '--deps', str(source)], cwd=root, env=env,
                            text=True, capture_output=True)
    if result.returncode:
        raise ValueError(f'lean --deps failed for {module}: {result.stdout}{result.stderr}')
    if 'prelude' in mask(source.read_text()).split():
        raise ValueError('project prelude requires guard review')
    resolved = set()
    for name in {'Init'} | edges[module]:
        candidates = [p / (name.replace('.', '/') + '.olean') for p in search_path]
        found = next((p for p in candidates if p.is_file()), None)
        if found is None:
            raise ValueError(f'unresolved/unapproved import {module} -> {name}')
        resolved.add(found.resolve())
    actual = {Path(p).resolve() for p in result.stdout.splitlines() if p.strip()}
    if resolved != actual:
        raise ValueError(f'header parser/lean --deps mismatch for {module}: '
                         f'expected={resolved}, actual={actual}')


def link_built_artifacts(build, private, modules):
    # Lean chooses the first search directory containing the module's root
    # namespace. Mirror the unchanged artifacts in that same private namespace.
    for module in modules:
        relative = Path(*module.split('.'))
        source = build / relative
        dest = private / relative.parent
        dest.mkdir(parents=True, exist_ok=True)
        for artifact in source.parent.glob(f'{source.name}.*'):
            if artifact.is_file():
                (dest / artifact.name).symlink_to(artifact)


def replay(root, targets, *, built=False, recompile=()):
    private_targets = set(recompile)
    if private_targets - set(targets):
        raise ValueError('recompile files must be selected for replay')
    if not targets:
        print('0 changed modules; kernel replay is VACUOUS (use --all for certification)', flush=True)
        return
    # Lean maps the imported .olean files. Bounded chunks help stay within vm.max_map_count limits.
    raw_chunk_size = os.environ.get('EK_REPLAY_CHUNK', '25')
    try:
        chunk_size = int(raw_chunk_size)
    except ValueError:
        chunk_size = 0
    if chunk_size <= 0:
        raise ValueError(f'EK_REPLAY_CHUNK must be a positive integer, got {raw_chunk_size!r}')
    project, _, _, edges = graph(root)
    lean, stdlib = toolchain(root)
    deps = external_paths(root)
    options = lean_options(root)
    order = closure_order(targets, project, edges)
    with tempfile.TemporaryDirectory(prefix='ek-guard-build-') as directory:
        private = Path(directory)
        lake_build = root / '.lake/build/lib/lean'
        compile_modules = private_targets if built else set(order)
        search_path = [lake_build, *deps] if built else [private, *deps]
        if built and private_targets:
            link_built_artifacts(lake_build, private, set(order) - private_targets)
            search_path.insert(0, private)
        env = {**os.environ, 'LEAN_PATH': os.pathsep.join(map(str, search_path)),
               'LEAN_SYSROOT': str(lean.parent.parent),
               'PATH': str(lean.parent) + os.pathsep + os.environ.get('PATH', '')}
        for module in order:
            source = project[module]
            validate_imports(root, module, source, edges, lean, [*search_path, stdlib], env)
            if module not in compile_modules:
                continue
            output = private / (module.replace('.', '/') + '.olean')
            output.parent.mkdir(parents=True, exist_ok=True)
            result = subprocess.run(['nice', '-n', '5', str(lean), *options, '-o', str(output), str(source)],
                                    cwd=root, env=env, text=True, capture_output=True)
            if result.returncode:
                raise ValueError(f'project compile failed for {module}: '
                                 f'{result.stdout}{result.stderr}')
            print(f'PROJECT-BUILD OK {module}', flush=True)
        replay_artifacts(root, targets, search_path, lean, chunk_size)
