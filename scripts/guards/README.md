# Guards

Run from any directory:

```sh
scripts/guards/run_all.sh --all
```

The command exits zero only after every gate and the mutation suite succeed.
`GUARDS OK` is the final success marker. Every subprocess must return
zero **and** emit its exact success-marker line. A final fingerprint check rejects
source/environment/guard changes during validation. Dependencies, toolchain,
manifests and project sources are never edited. Python 3.10+ and the pinned
Lean executable under `$ELAN_HOME/toolchains` (default `~/.elan/toolchains`)
are required. The Python 3.10 TOML fallback accepts the repository's simple
`[[lean_lib]]` tables and rejects unsupported table/library syntax; Python
3.11+ uses `tomllib`. In a Palomar checkout the generator check reads the
compiled proof library and its dependencies to recover declaration ranges.

## Gates

1. Run `scripts/check_frozen_anchors.py` against the statement manifest.
   The lint also checks that every frozen file has exactly one manifest owner.
2. Call the module checker's (`scripts/guards/check_lean_modules.py`) `check_file` and `check_comparator` functions
   for **every** discovered Lean file and Comparator configuration, and enforce
   the repository's 100-character line limit. This Git-free adapter deliberately
   avoids the upstream CLI's tracked-file discovery, which invokes Git and can
   miss new files. Header, symlink, size, visibility and Comparator checks use
   the shared implementation unchanged.
3. Lint all project/tool Lean sources, with nested comments, strings, raw
   strings and character literals masked while preserving positions. Match
   forbidden constructs anywhere on the line: `elab`, `elab_rules`, `macro`,
   `macro_rules`, `syntax`, all specified `run_*`/`by_elab` commands, `addDecl`,
   `set_option debug.*`, elaborator attributes in both attribute forms,
   `sorry`/`admit`, `axiom`/`constant`, `sorryAx`, and `native_decide`.
   Interpolated strings currently fail closed because their holes execute Lean
   terms and cannot safely be masked as ordinary string contents.
   A draft `sorry` must occupy the exact manifest-validated proof span. A
   Comparator exception requires a config under `palomar/`, a module in the
   dedicated `RegistryChallenges` library, and a byte-for-byte match from the
   generator check. The guard checks the reviewed Lake library tables, then Lake
   confirms that each Challenge and Solution has exactly one library owner.
   Regeneration reads the frozen declarations and parses each supporting theorem
   at its compiler-recorded range. Support proofs must use a direct `:= by`
   layout. The guard also checks for a statement-level hole for each configured
   theorem. Only these proof holes, the complete
   cache-reset command before each copied declaration, and its two exact Lean
   imports qualify. A Challenge may
   import only trusted dependencies and must have no project importer.
   Solutions contain public imports of proof library modules. `admit` is never
   excepted.
4. Read library names and roots from `lakefile.toml`. Compare the complete
   library set with `isolation.json`, whose values are the allowed library
   names for each consumer. Check every module's transitive project import
   closure, plus draft-anchor and provider quarantine. Newly introduced
   libraries require an entry in the isolation policy. Adding `lakefile.lean` also fails
   closed because this guard reads the pinned TOML configuration. Missing/unknown imports fail;
   external imports must resolve in manifest-package sources/caches or the
   pinned toolchain. External packages are the explicit trust boundary;
   project-to-project edges are never treated as external. Provider-to-own-anchor
   reachability is checked even when every frozen theorem has a proof. A zero-draft quarantine is
   explicitly reported `VACUOUS`.
5. Compile the selected modules' project import closure, one target at a time
   under `nice -n 5`, into a fresh temporary directory. Invoke the pinned Lean
   executable directly, with the lakefile Lean options (including
   `autoImplicit=false`), an explicit search path and sysroot, so Lake
   cannot schedule dependency builds. This is a project-only validation build;
   it does not run Lake, rebuild packages or reuse stale project artifacts.
   For each compiled file compare the header parser's imports with actual
   `lean --deps` output. This also covers qualified, private and multiple imports.
   Replay each selected module's **exact** `.olean`/`.olean.server`/
   `.olean.private` constant map with `Lean.Kernel.Environment.replay` against
   its imports. Private theorem proofs are included. Missing artifact parts,
   unrecognized unsafe/partial project constants, replay errors and missing target
   records fail. [`KernelReplay.lean`](KernelReplay.lean) is the standalone driver for this
   check. Its entry point calls an `unsafe` replay routine so it can use Lean's
   `Environment.freeRegions` to release the imported environment's compacted regions
   after each replay. No library declaration uses `unsafe`. The static lint exempts
   only `scripts/guards/KernelReplay.lean` from the `unsafe`/`partial` source rule.
   Compiler-generated `._unsafe_rec` runtime helpers are logged as skipped,
   matching Lean's replay API; safe definitions and proofs cannot use these
   unsafe implementations as logical evidence. The driver derives from LeanChecker
   with upstream attribution and selects modules by exact name.
6. Run `mutations/run.py`. It copies two real frozen anchors and their provider
   into a disposable project and plants violations there, never in the live
   tree. Each negative must fail in its intended layer with the expected
   diagnostic. Positive controls ensure masking and generated Challenge
   exceptions work and exact replay excludes a forged child module.

The import graph uses source headers across the whole project. For every
module in the replay build closure, the compiler validates that parser against
its resolved direct dependencies; the subsequent closure traversal therefore
also covers indirect imports. A full run validates every library module, including the
two-well, tied-saddle, slow-spectrum and merger-hierarchy results.

## Changed-module selection without Git

The suite never invokes Git. With no selection
arguments it conservatively replays **all** library modules. `--all` explicitly
requests the same coverage and is required for a complete check of the library.

The kernel replay runs in chunks of 25 modules per Lean process, because each process maps every
imported `.olean` and a single process for the whole library can exceed the system limit
`vm.max_map_count`. Set `EK_REPLAY_CHUNK` to another positive integer to change the chunk size.

To establish a trusted content baseline after a passing full run:

```sh
scripts/guards/run_all.sh --all --snapshot-out /tmp/ek-baseline.json
scripts/guards/run_all.sh --baseline /tmp/ek-baseline.json
```

Baseline comparison inventories all library sources, including untracked/new
files. Module deletion or configuration changes trigger a full replay. A
zero-change result prints `0 changed modules` and `VACUOUS`; it is not full
kernel certification. Never replace a baseline before checking the changes.

Alternatively, supply a complete list of paths relative to the project root:

```sh
scripts/guards/run_all.sh --changed-file EyringKramer/Foundations/Gibbs.lean
```

Repeat `--changed-file` for additional files. This mode trusts the caller to
supply the complete list; it cannot discover an omitted file. Changed-only
replay does not certify unchanged downstream consumers that elaborators might
have affected. Use a full run (`--all`) for a complete check.

## Read-only dependency caches

Missing cached imports fail with a diagnostic; the suite never builds them.
If another checkout has the missing compiled artifacts, pass package directories
through the colon-separated `EK_GUARD_CACHE_ROOTS` environment variable:

```sh
EK_GUARD_CACHE_ROOTS=/path/to/other-checkout/.lake/packages/TauCeti \
  scripts/guards/run_all.sh --all
```

Each package must be named in the current Lake manifest. Its complete Lean
source inventory and available toolchain/Lake configuration must byte-match
the pinned local package before the extra cache is accepted. Its artifacts
are read only, just like the normal dependency cache. Extra caches take
priority for their module prefixes and must contain the needed import closure. Cache paths are never
automatically discovered. Normal compiled dependencies remain within the
project's trust boundary. The guard reads dependency artifacts from the specified caches.


## Mutation coverage and limits

`python3 scripts/guards/mutations/run.py` runs the regressions separately.
They cover every forbidden token and attribute form, inline commands, raw
strings, executable interpolation, custom axioms/constants/placeholders,
module header/line limits, missing imports, a newly added library and an
indirect library bridge, direct/transitive draft/provider imports, provider
reverse imports, Comparator Solution holes, Challenge `admit`, single/multiple-import and equal
Challenges, frozen byte/body/ownership drift, new/untracked file selection,
empty-selection reporting, input changes during validation, missing private
proof artifacts, and status-plus-marker enforcement.

The kernel mutation compiles an environment-hacked proof of `False` with
`debug.skipKernelTC` and requires an actual kernel type-mismatch rejection.
A separate exact-name control puts that forged artifact below a valid root
and verifies that replaying the root does not select the child.

Five test cases cover four kinds of changes to frozen declarations. The cases
add 65 excess explicit hypotheses, hide those obligations in a bundle or in a
Prop alias, substitute a zero/default definition at the correct codomain, or
defer a definition's characterization. The frozen **identity** gate must reject
each change.
Compilation and kernel replay check the proofs separately. Checking mathematical
fidelity requires comparing the recorded statements with their intended meaning.

Changes to these guards should extend the mutation suite so that every new
check has a negative control.
