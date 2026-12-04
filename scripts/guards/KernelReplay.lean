/-
Exact-module adaptation of LeanChecker.replayFromImports (Lean 4, Apache 2.0).
Original authors: Kim Morrison, Sebastian Ullrich.
-/
module

import Lean.CoreM
import Lean.Replay

open Lean

/-- Replay exactly one file, including its private theorem proofs. -/
unsafe def replayExact (modName : Name) : IO Unit := do
  let file ← findOLean modName
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  for part in #[file, server, priv] do
    unless ← part.pathExists do
      throw <| IO.userError ("missing module artifact: " ++ toString part)
  let parts ← readModuleDataParts #[file, server, priv]
  if h : parts.size = 0 then
    throw <| IO.userError "empty module data"
  else
  let (mod, _) := parts[0]
  let (_, state) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport state mod.imports {} 0 false false (isModule := true)
  try
    let mut constants := {}
    let mut compilerHelpers := 0
    for name in parts[parts.size - 1].1.constNames, ci in parts[parts.size - 1].1.constants do
      if (ci.isPartial || ci.isUnsafe) && !name.toString.endsWith "._unsafe_rec" then
        throw <| IO.userError ("unreplayable unsafe/partial constant: " ++ toString name)
      if ci.isUnsafe || ci.isPartial then
        compilerHelpers := compilerHelpers + 1
        IO.println ("KERNEL-COMPILER-HELPER SKIPPED " ++ toString name)
      constants := constants.insert name ci
    discard <| env.toKernelEnv.replay constants
    IO.println ("KERNEL-MODULE OK " ++ toString modName ++
      " constants=" ++ toString constants.size ++ " compiler_helpers=" ++ toString compilerHelpers)
  finally
    env.freeRegions

/-- A list of exact names, never module prefixes. -/
public unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if args.isEmpty then
    throw <| IO.userError "expected at least one exact module name"
  for arg in args do
    replayExact arg.toName
  IO.println "KERNEL-REPLAY OK"
  return 0
