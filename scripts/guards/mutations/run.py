#!/usr/bin/env python3
"""Permanent adversarial regressions. All planted violations live in disposable copies."""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from common import HERE, ROOT, checked, files, frozen_checker, mask
from replay import external_paths, selected, snapshot, toolchain
from static import manifest
from inputs import fingerprint
from palomar_fixture import CHALLENGE, CONFIG, PROOFS, SOLUTION, install, reject_support_helper


class Mutations:
    def __init__(self, source, root):
        self.source, self.root, self.count = source, root, 0
        data = manifest(source)
        # Two real anchors suffice for identity/quarantine tests, without a fabricated baseline.
        ids = {'def-TimeCoeff_v1', 'thm-TimeCoeffExplicit_v1'}
        data['anchors'] = [a for a in data['anchors'] if a['id'] in ids]
        if len(data['anchors']) != 2:
            raise ValueError('mutation baseline anchors unavailable')
        paths = {a['path'] for a in data['anchors']}
        paths |= {a['implementation']['module'].replace('.', '/') + '.lean'
                  for a in data['anchors'] if a['kind'] == 'theorem'}
        paths |= {'scripts/check_frozen_anchors.py', 'lakefile.toml', 'lean-toolchain',
                  'lake-manifest.json', 'formalization/environment.json'}
        for path in paths:
            target = root / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / path, target)
        shutil.copytree(source / 'scripts/guards', root / 'scripts/guards',
                        ignore=shutil.ignore_patterns('__pycache__'))
        (root / 'formalization/manifest.json').write_text(json.dumps(data))
        (root / '.lake').mkdir()
        (root / '.lake/packages').symlink_to(source / '.lake/packages')
        self.definition = root / 'EyringKramer/Frozen/Defs/TimeCoeff.lean'
        # A frozen theorem to mutate: a DRAFT_SORRY one if the manifest has any, else a SEALED one
        # (the fixture must not be hard-coded).
        theorems = [a for a in json.loads((root / 'formalization/manifest.json').read_text())['anchors']
                    if a['kind'] == 'theorem']
        drafts = [a for a in theorems if a['state'] == 'DRAFT_SORRY']
        chosen = (drafts or theorems)[0]
        self.theorem = root / chosen['path']
        self.theorem_draft = bool(drafts)
        self.extra = root / 'EyringKramer/Mutation.lean'

    def reject(self, label, layer, diagnostic, arguments=()):
        result = subprocess.run([sys.executable, str(HERE / 'guard.py'), layer,
                                 '--root', str(self.root), *arguments], text=True, capture_output=True)
        output = result.stdout + result.stderr
        # Attribute the rejection to the intended layer and reason, never an unrelated failure.
        if result.returncode == 0 or f'{layer.upper()} FAILED:' not in output or diagnostic not in output:
            raise ValueError(f'{label}: intended {layer}/{diagnostic} did not reject:\n{output}')
        self.count += 1
        print(f'MUTATION CAUGHT [{layer}] {label}: {diagnostic}', flush=True)

    def extra_case(self, label, text, layer, diagnostic):
        self.extra.write_text(text)
        try:
            self.reject(label, layer, diagnostic)
        finally:
            self.extra.unlink()

    def changed_case(self, label, path, text, layer, diagnostic):
        old = path.read_bytes()
        path.write_text(text)
        try:
            self.reject(label, layer, diagnostic)
        finally:
            path.write_bytes(old)

    def run(self):
        # Every forbidden token, including one after an inline command prefix.
        words = ['elab', 'elab_rules', 'macro', 'macro_rules', 'syntax', 'run_cmd', 'run_elab',
                 'run_meta', 'run_tac', 'by_elab', 'addDecl', 'native_decide', 'sorryAx']
        for word in words:
            self.extra_case('inline ' + word, 'module\nopen Lean in ' + word + ' bad\n',
                            'lint', 'forbidden construct')
        for text in ['set_option debug.skipKernelTC true', 'set_option\n debug.foo true',
                     '@[command_elab foo] def bad := 1', '@[term_elab foo] def bad := 1',
                     '@[tactic foo] def bad := 1', '@[macro foo] def bad := 1',
                     'attribute [command_elab foo] bad', 'attribute [term_elab foo] bad',
                     'attribute [tactic foo] bad', 'attribute [macro foo] bad']:
            self.extra_case(text, 'module\nopen Lean in ' + text + '\n', 'lint',
                            'forbidden construct')
        for text in ['unsafe def bad : Nat := 1',
                     'partial def bad (n : Nat) : Nat := bad n']:
            self.extra_case(text, 'module\n' + text + '\n', 'lint', 'forbidden construct')
        for text in ['axiom bad : False', 'constant bad : False',
                     'theorem bad : False := by sorry', 'theorem bad : False := by admit']:
            self.extra_case(text, 'module\n' + text + '\n', 'frozen', 'forbidden' if
                            text.startswith(('axiom', 'constant')) else 'unauthorized')
        self.extra_case('inline axiom bypass', 'module\nopen Lean in axiom bad : False\n',
                        'lint', 'forbidden construct')
        self.extra_case('inline constant bypass', 'module\nopen Lean in constant bad : False\n',
                        'lint', 'forbidden construct')
        self.extra_case('missing module header', 'def bad := 1\n', 'modules', 'not a module')
        self.extra_case('line cap', 'module\n--' + 'x' * 101 + '\n', 'modules', 'exceeds 100')
        self.extra_case('missing import', 'module\nimport GhostLibrary.Hidden\n',
                        'isolation', 'unresolved/unapproved import')
        # Use a frozen theorem in state DRAFT_SORRY, if the manifest has one.
        drafts = [a for a in json.loads((self.root / 'formalization/manifest.json').read_text())['anchors']
                  if a['kind'] == 'theorem' and a['state'] == 'DRAFT_SORRY']
        if not drafts:
            print('MUTATION SKIPPED [isolation] draft quarantine: no DRAFT_SORRY anchor in the manifest (vacuous)')
            return self._after_draft_cases()
        target = drafts[0]['path'][:-5].replace('/', '.')
        provider = drafts[0]['implementation']['module']
        self.extra_case('draft import', f'module\npublic import {target}\n',
                        'isolation', 'draft anchor quarantine')
        self.extra_case('draft provider import', f'module\npublic import {provider}\n',
                        'isolation', 'draft provider quarantine')
        self.extra_case('multiple imports on line', f'module\nimport Init {target}\n',
                        'isolation', 'draft anchor quarantine')
        middle = self.root / 'EyringKramer/Middle.lean'
        middle.write_text(f'module\nimport {provider}\n')
        try:
            self.extra_case('transitive provider import', 'module\nimport EyringKramer.Middle\n',
                            'isolation', 'draft provider quarantine')
        finally:
            middle.unlink()
        self.changed_case('provider reverse import', self.root / (provider.replace('.', '/') + '.lean'),
                          f'module\nimport {target}\n', 'isolation', 'reverse-imports')
        self._after_draft_cases()

    def _after_draft_cases(self):
        self.library_bridge()
        self.comparator()
        if (self.source / 'RegistryEntries').is_dir():
            diagnostic = reject_support_helper(self.source)
            self.count += 1
            print(f'MUTATION CAUGHT [generator] real support proof under where: {diagnostic}',
                  flush=True)
        self.audit_negatives()
        self.selection()
        self.subprocess_contract()
        self.masking()
        self.input_drift()
        self.cache_identity()
        self.project_options()
        self.safe_recursion()
        self.kernel()

    def library_bridge(self):
        alternate = self.root / 'lakefile.lean'
        alternate.write_text('import Lake\nopen Lake DSL\npackage EyringKramer\n')
        try:
            self.reject('alternate Lake configuration bypass', 'isolation', 'lakefile.lean requires guard review')
        finally:
            alternate.unlink()
        config = self.root / 'lakefile.toml'
        old = config.read_text()
        self.changed_case('unreviewed new lean_lib', config,
                          old + '\n[[lean_lib]]\nname = "Bridge"\n',
                          'isolation', 'lean_lib set changed')
        policy_path = self.root / 'scripts/guards/isolation.json'
        policy_old = policy_path.read_bytes()
        config.write_text(old + '\n[[lean_lib]]\nname = "Bridge"\n'
                          '\n[[lean_lib]]\nname = "Forbidden"\n')
        policy = json.loads(policy_old)
        policy['libraries']['EyringKramer'].append('Bridge')
        policy['libraries'].update({'Bridge': ['Bridge', 'Forbidden'], 'Forbidden': ['Forbidden']})
        policy_path.write_text(json.dumps(policy))
        (self.root / 'Bridge.lean').write_text('module\nimport Forbidden\n')
        (self.root / 'Forbidden.lean').write_text('module\n')
        try:
            self.extra_case('new-library transitive bridge', 'module\nimport Bridge\n',
                            'isolation', 'EyringKramer.Mutation -> Bridge -> Forbidden')
        finally:
            config.write_text(old)
            policy_path.write_bytes(policy_old)
            (self.root / 'Bridge.lean').unlink()
            (self.root / 'Forbidden.lean').unlink()

    def comparator(self):
        install(self.root, self.source)
        config = self.root / CONFIG
        challenge = self.root / CHALLENGE
        solution = self.root / SOLUTION
        proofs = self.root / PROOFS
        data = json.loads(config.read_text())
        surface = challenge.read_text()
        reset = next(line for line in surface.splitlines() if line.startswith("run_cmd "))
        imports = solution.read_text()
        stale = 'stale or missing'
        try:
            checked([sys.executable, str(HERE / 'guard.py'), 'lint', '--root', str(self.root)],
                    'LINT OK', cwd=self.root)
            checked([sys.executable, str(HERE / 'guard.py'), 'modules', '--root', str(self.root)],
                    'MODULES OK', cwd=self.root)
            if ':= by sorry' not in surface or ':= by\n  sorry' not in surface:
                raise ValueError('Challenge positive control must exercise both proof layouts')
            print('POSITIVE CONTROL: generated Challenge accepts inline and wrapped theorem holes',
                  flush=True)
            self.changed_case('Solution reexports no target', proofs,
                              proofs.read_text().replace('theorem test ', 'theorem other '),
                              'modules', 'does not reexport public theorem EyringKramer.test')
            self.changed_case('Solution sorry', solution, imports + 'theorem bad : True := by sorry\n',
                              'frozen', stale)
            self.changed_case('Challenge admit', challenge,
                              surface.replace('sorry', 'admit'), 'frozen', stale)
            self.changed_case('stray sorry in a Challenge definition', challenge,
                              surface + 'def mistaken : Nat := by sorry\n', 'lint', stale)
            self.changed_case('sorry nested in a Challenge theorem proof', challenge,
                              surface.replace(':= by sorry', ':= by\n  exact by sorry'),
                              'lint', stale)
            self.changed_case('unlisted Challenge theorem hole', challenge,
                              surface + 'public theorem extra : True := by sorry\n',
                              'lint', stale)
            self.extra_case('exact reset in a library file', 'module\n' + reset + '\n',
                            'lint', 'forbidden construct')
            for label, altered in (
                ('modified reset', surface.replace('run_cmd Lean', 'run_cmd  Lean', 1)),
                ('continued reset', surface.replace(reset, reset + '\n  |> fun _ => env', 1)),
                ('duplicated reset', surface.replace(reset, reset + '\n' + reset, 1)),
                ('reset after the last theorem', surface.replace(
                    'theorem test : True := by sorry\n', 'theorem test : True := by sorry\n\n' + reset + '\n')),
                ('modified support signature', surface.replace('theorem support ',
                                                               'theorem support (h : True)\n    ', 1)),
                ('brace in the generated module comment', surface.replace('The reset', 'The {reset}')),
                ('changed copied docstring', surface.replace('Copied documentation', 'New documentation')),
                ('Challenge imports the library', surface.replace('public import Lean',
                                       'public import Lean\npublic import EyringKramer.ComparatorProofs')),
            ):
                if altered == surface:
                    raise ValueError(f'{label}: fixture was not changed')
                self.changed_case(label, challenge, altered, 'lint', stale)
            challenge.write_text(surface + '\n' + reset + '\n')
            try:
                result = subprocess.run([sys.executable, str(HERE / 'run.py'),
                                         '--root', str(self.root), '--no-modules'],
                                        text=True, capture_output=True)
                if result.returncode == 0 or stale not in result.stderr:
                    raise ValueError('guard runner did not reject generator drift: '
                                     + result.stdout + result.stderr)
                self.count += 1
                print('MUTATION CAUGHT [runner] stale Challenge rejected before replay')
            finally:
                challenge.write_text(surface)
            for line in ('public import Lean', 'import all Lean.Meta.Match.Match'):
                self.extra_case(f'Palomar-only {line} in a library file', 'module\n' + line + '\n',
                                'lint', 'forbidden Palomar import')
            self.changed_case('Solution imports a dependency', solution, imports + 'public import Init\n',
                              'isolation', stale)
            module = data['challenge_module']
            self.extra_case('Challenge imported', f'module\nimport {module}\n',
                            'frozen', 'Challenge module')
            self.extra_case('Challenge imported with multiple names', f'module\nimport Init {module}\n',
                            'isolation', 'Challenge imported')
            self.extra_case('Challenge exception under multiple imports', f'module\nimport Init {module}\n',
                            'lint', 'Challenge imported')
            self.changed_case('Challenge equals Solution', config,
                              json.dumps(dict(data, challenge_module=data['solution_module'])),
                              'frozen', 'other than solution_module')
            self.extra.write_text(surface)
            try:
                self.changed_case('library module self-enrolls as a Challenge', config,
                                  json.dumps(dict(data, challenge_module='EyringKramer.Mutation')),
                                  'lint', 'challenge_module must be under RegistryEntries.Challenge')
            finally:
                self.extra.unlink()
            unlisted = challenge.with_name('Unlisted.lean')
            unlisted.write_text(surface)
            try:
                self.reject('unlisted file within the Challenge root', 'lint', 'forbidden Palomar import')
            finally:
                unlisted.unlink()
            misplaced = self.root / 'comparator.json'
            config.rename(misplaced)
            try:
                self.reject('config outside palomar/', 'lint', 'under palomar/')
            finally:
                misplaced.rename(config)
            lakefile = self.root / 'lakefile.toml'
            tables = '[[lean_lib]]'
            original = lakefile.read_text()
            header, proof_lib, challenge_lib, solution_lib = original.split(tables)
            reviewed = 'expected the reviewed registry lean_lib tables'
            self.changed_case('Lake root no longer owns the Challenge', lakefile,
                              original.replace('roots = ["RegistryEntries.Challenge"]',
                                               'roots = ["Other"]'), 'lint', reviewed)
            for glob in (module, 'RegistryEntries.Challenge.+'):
                modified = proof_lib.replace('"EyringKramer.+"]', f'"EyringKramer.+", "{glob}"]')
                for position, libraries in (
                    ('first', [modified, challenge_lib, solution_lib]),
                    ('last', [challenge_lib, solution_lib, modified]),
                ):
                    self.changed_case(f'competing Challenge glob {glob}, proof library {position}',
                                      lakefile, tables.join([header, *libraries]), 'modules', reviewed)
            self.changed_case('ancestor root captures Challenge and Solution', lakefile, tables.join(
                [header, proof_lib + 'roots = ["EyringKramer", "RegistryEntries"]\n',
                 challenge_lib, solution_lib]), 'modules', reviewed)
            self.changed_case('competing Solution glob', lakefile,
                              original.replace('"EyringKramer.+"]',
                                               f'"EyringKramer.+", "{data["solution_module"]}"]'),
                              'modules', reviewed)
        finally:
            config.unlink()
            challenge.unlink()
            solution.unlink()
            proofs.unlink()
            shutil.rmtree(self.root / 'scripts/palomar')

    def audit_negatives(self):
        # Five cases exercise four kinds of changes to frozen declarations.
        # Mechanical rejection is byte fidelity, not a claim to automate source semantics.
        original = self.theorem.read_text()
        text = original.replace('theorem timeCoeff_explicit', 'theorem timeCoeff_explicit ' +
                                ' '.join(f'(h{i} : True)' for i in range(65)))
        if text == original:
            raise ValueError('explicit binder fixture did not mutate the target')
        self.changed_case('audit: 65 excess explicit hypotheses', self.theorem, text,
                          'frozen', 'prefix hash drift')
        bundle = 'structure Obligations : Prop where\n' + ''.join(
            f'  h{i} : True\n' for i in range(65))
        text = original.replace('theorem timeCoeff_explicit',
                                bundle + '\ntheorem timeCoeff_explicit (h : Obligations)')
        self.changed_case('audit: 65 obligations hidden in bundle', self.theorem, text,
                          'frozen', 'prefix hash drift')
        alias = 'def Obligations : Prop := ' + ' ∧ '.join(['True'] * 65) + '\n'
        text = original.replace('theorem timeCoeff_explicit',
                                alias + 'theorem timeCoeff_explicit (h : Obligations)')
        self.changed_case('audit: 65 obligations hidden in Prop alias', self.theorem, text,
                          'frozen', 'prefix hash drift')
        original = self.definition.read_text()
        # Keep the exported type/carrier, replace only the definiens by a fallback.
        start = original.index('  | 0 =>', original.index('def timeCoeff'))
        stop = original.index('\nend EyringKramer', start)
        text = original[:start] + ':= fun _ => if True then 0 else 0\n' + original[stop:]
        self.changed_case('audit: right codomain with zero fallback', self.definition, text,
                          'frozen', 'whole-file definition anchor hash drift')
        deferred = original[:start] + ':= fun _ => 1\n' + original[stop:]
        deferred += '\n-- Audit admits: source characterization will be proved later.\n'
        self.changed_case('audit: characterization promised later', self.definition,
                          deferred,
                          'frozen', 'whole-file definition anchor hash drift')
        new = self.root / 'EyringKramer/Frozen/Defs/Unowned.lean'
        import re as _re
        body = _re.sub(r'(-- FROZEN_ANCHOR_PROOF_BEGIN\n)(.*?)(\n\s*-- FROZEN_ANCHOR_PROOF_END)',
                       lambda m: m.group(1) + '  by trivial' + m.group(3), self.theorem.read_text(),
                       count=1, flags=_re.S)
        self.changed_case('frozen theorem body changed', self.theorem, body, 'frozen',
                          'exactly the single authorized' if self.theorem_draft else 'trivial assembly')
        new.write_text('module\n')
        try:
            self.reject('unmanifested frozen file', 'frozen', 'manifest owner')
        finally:
            new.unlink()

    def selection(self):
        baseline = self.root / 'baseline.json'
        baseline.write_text(json.dumps(snapshot(self.root)))
        modules, _ = selected(self.root, baseline=baseline)
        if modules:
            raise ValueError('unchanged baseline should select zero modules')
        output = checked([sys.executable, str(HERE / 'guard.py'), 'replay', '--root', str(self.root),
                          '--baseline', str(baseline)], 'REPLAY OK', cwd=self.root)
        if '0 changed modules' not in output or 'VACUOUS' not in output:
            raise ValueError('empty replay did not report vacuity')
        self.extra.write_text('module\npublic theorem fresh : True := True.intro\n')
        try:
            modules, _ = selected(self.root, baseline=baseline)
            if modules != ['EyringKramer.Mutation']:
                raise ValueError(f'new/untracked module omitted: {modules}')
            self.count += 1
            print('MUTATION CAUGHT [selection] new/untracked file included; zero case explicit')
        finally:
            self.extra.unlink()
            baseline.unlink()

    def subprocess_contract(self):
        for code, label in [("print('OK'); raise SystemExit(1)", 'stale success marker'),
                            ("print('not the marker')", 'zero exit without marker')]:
            try:
                checked([sys.executable, '-c', code], 'OK', cwd=self.root)
            except ValueError:
                self.count += 1
                print(f'MUTATION CAUGHT [subprocess] {label}', flush=True)
            else:
                raise ValueError(f'accepted {label}')

    def masking(self):
        cases = ['-- elab sorry\n', '/- outer /- run_cmd -/ axiom -/\n',
                 '"escaped \\" elab"', 'r##" quote " /- axiom "##', "'\\\"'", "'a'", "'\\u{22}'"]
        for text in cases:
            if mask(text).strip():
                raise ValueError(f'comment/string/char not masked: {text!r}')
        code = mask('r#"ignore "# open Lean in elab "bad" : term => pure ()')
        if 'elab' not in code:
            raise ValueError('raw string swallowed following elaborator')
        self.extra_case('raw string followed by inline elab',
                        'module\ndef s := r#"ignore /-"#\nopen Lean in elab "bad" : term => pure ()\n',
                        'lint', 'forbidden construct')
        try:
            mask('s!"{by run_tac pure ()}"')
        except ValueError:
            self.count += 1
            print('MUTATION CAUGHT [lexer] executable string interpolation')
        else:
            raise ValueError('interpolation hole masked as inert string')

    def input_drift(self):
        before = fingerprint(self.root)
        self.extra.write_text('module\n')
        try:
            if fingerprint(self.root) == before:
                raise ValueError('concurrent input addition went undetected')
            self.count += 1
            print('MUTATION CAUGHT [input identity] source added during validation')
        finally:
            self.extra.unlink()

    def cache_identity(self):
        previous = os.environ.get('EK_GUARD_CACHE_ROOTS')
        try:
            # Mathlib is not first in the Lake manifest; an overlay must be first
            # because Lean resolves a prefix to one directory, not per-file fallback.
            canonical = self.root / '.lake/packages/mathlib'
            os.environ['EK_GUARD_CACHE_ROOTS'] = str(canonical)
            if external_paths(self.root)[0] != (canonical / '.lake/build/lib/lean').resolve():
                raise ValueError('supplemental package cache did not take prefix priority')
            print('POSITIVE CONTROL [cache]: supplemental prefix takes priority')
            with tempfile.TemporaryDirectory(prefix='ek-cache-mutation-') as directory:
                fake = Path(directory) / 'mathlib'
                fake.mkdir()
                (fake / 'Wrong.lean').write_text('module\n')
                os.environ['EK_GUARD_CACHE_ROOTS'] = str(fake)
                try:
                    external_paths(self.root)
                except ValueError as exc:
                    if 'differ from pinned package' not in str(exc):
                        raise
                    self.count += 1
                    print('MUTATION CAUGHT [cache identity] mismatched package source')
                else:
                    raise ValueError('mismatched cache sources were accepted')
        finally:
            if previous is None:
                os.environ.pop('EK_GUARD_CACHE_ROOTS', None)
            else:
                os.environ['EK_GUARD_CACHE_ROOTS'] = previous

    def project_options(self):
        self.extra.write_text('module\npublic def accidental (x : α) : α := x\n')
        try:
            self.reject('implicit binder rejected under pinned autoImplicit=false', 'replay',
                        'Unknown identifier', ('--changed-file', 'EyringKramer/Mutation.lean'))
        finally:
            self.extra.unlink()

    def safe_recursion(self):
        output = checked([sys.executable, str(HERE / 'guard.py'), 'replay',
                          '--root', str(self.root), '--changed-file',
                          'EyringKramer/Frozen/Defs/TimeCoeff.lean'], 'REPLAY OK', cwd=self.root)
        if 'KERNEL-COMPILER-HELPER SKIPPED EyringKramer.timeCoeff._unsafe_rec' not in output:
            raise ValueError('safe recursion did not report its compiler implementation helper')
        print('POSITIVE CONTROL [kernel]: logical recursion checked; runtime helper reported')

    def kernel(self):
        lean, _ = toolchain(self.root)
        with tempfile.TemporaryDirectory(prefix='ek-kernel-mutation-') as directory:
            build = Path(directory)
            env = os.environ.copy()
            env['LEAN_PATH'] = str(build)
            env['LEAN_SYSROOT'] = str(lean.parent.parent)
            env['PATH'] = str(lean.parent) + os.pathsep + env.get('PATH', '')
            source = build / 'Mutation.lean'
            source.write_text((HERE / 'mutations/forged.lean.txt').read_text())
            result = subprocess.run(['nice', '-n', '5', str(lean), '-o', str(build / 'Mutation.olean'),
                                     str(source)], cwd=build, env=env, text=True, capture_output=True)
            if result.returncode:
                raise ValueError('kernel mutation did not compile: ' + result.stdout + result.stderr)
            result = subprocess.run(['nice', '-n', '5', str(lean), '--run',
                                     str(HERE / 'KernelReplay.lean'), 'Mutation'], cwd=build, env=env,
                                    text=True, capture_output=True)
            output = result.stdout + result.stderr
            if result.returncode == 0 or 'while replaying declaration' not in output:
                raise ValueError('kernel did not reject forged proof: ' + output)
            self.count += 1
            print('MUTATION CAUGHT [kernel] compiled skipKernelTC forgery: ' + output.strip())
            # Exact-name control: bad child must not be replayed when parent alone is requested.
            (build / 'Parent').mkdir()
            shutil.copyfile(build / 'Mutation.olean', build / 'Parent/Bad.olean')
            source = build / 'Parent.lean'
            source.write_text('module\npublic theorem good : True := True.intro\n')
            result = subprocess.run(['nice', '-n', '5', str(lean), '-o', str(build / 'Parent.olean'), str(source)],
                                    cwd=build, env=env, text=True, capture_output=True)
            if result.returncode:
                raise ValueError(result.stdout + result.stderr)
            output = checked(['nice', '-n', '5', str(lean), '--run', str(HERE / 'KernelReplay.lean'), 'Parent'],
                             'KERNEL-REPLAY OK', cwd=build, env=env)
            if 'KERNEL-MODULE OK Parent constants=' not in output or 'Parent.Bad' in output:
                raise ValueError('replay did not use an exact module name')
            print('POSITIVE CONTROL [kernel]: exact Parent excludes forged Parent.Bad')
            private = build / 'Parent.olean.private'
            old = private.read_bytes()
            private.unlink()
            try:
                result = subprocess.run(['nice', '-n', '5', str(lean), '--run', str(HERE / 'KernelReplay.lean'),
                                         'Parent'], cwd=build, env=env, text=True, capture_output=True)
                if result.returncode == 0 or 'missing module artifact' not in result.stderr:
                    raise ValueError('missing private proof part was accepted')
                self.count += 1
                print('MUTATION CAUGHT [kernel] missing private theorem-proof artifact')
            finally:
                private.write_bytes(old)



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=ROOT)
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix='ek-guard-mutations-') as directory:
            # Place the fixture below a parent .lake directory to test that layout too.
            fixture = Path(directory) / '.lake/project'
            fixture.mkdir(parents=True)
            suite = Mutations(args.root.resolve(), fixture)
            suite.run()
            print(f'{suite.count} mutations rejected by their intended layer')
    except Exception as exc:
        print(f'MUTATIONS FAILED: {exc}', file=sys.stderr)
        return 1
    print('MUTATIONS OK')
    return 0


if __name__ == '__main__':
    sys.exit(main())
