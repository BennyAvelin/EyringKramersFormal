/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Lake
import all Lake.Load.Package

/-! Verify that both Lake module membership tests identify the dedicated library. -/

open Lake Lean

public def main (args : List String) : IO Unit := do
  let (elan, some lean, some lake) ← findInstall?
    | throw <| IO.userError "could not locate the pinned Lean and Lake installations"
  let .ok env ← (Lake.Env.compute lake lean elan).toBaseIO
    | throw <| IO.userError "could not initialize Lake"
  let wsDir ← IO.currentDir
  let (some pkg, _) ← (loadPackage { wsDir, lakeEnv := env, relConfigFile := "lakefile.toml" }).run?
    | throw <| IO.userError "could not load the Lake TOML package"
  for moduleName in args do
    let mod := moduleName.toName
    let expected := if (`RegistryEntries.Challenge).isPrefixOf mod then
      `RegistryChallenges
    else
      `RegistrySolutions
    let localOwners := (pkg.leanLibs.filter (·.isLocalModule mod)).map (·.name)
    let buildOwners := (pkg.leanLibs.filter (·.isBuildableModule mod)).map (·.name)
    let some resolved := pkg.findModule? mod
      | throw <| IO.userError (mod.toString ++ ": Lake could not resolve the module")
    unless localOwners == #[expected] && buildOwners == #[expected] do
      throw <| IO.userError (mod.toString ++ ": expected only " ++ expected.toString ++
        "; Lake local " ++ toString localOwners ++ ", buildable " ++ toString buildOwners)
    let source := Lean.modToFilePath wsDir mod "lean"
    unless resolved.lib.name == expected &&
        (← IO.FS.realPath resolved.leanFile) == (← IO.FS.realPath source) do
      throw <| IO.userError (mod.toString ++ ": Lake resolves to an unexpected source file")
  IO.println ("Lake ownership OK (" ++ toString args.length ++ " Challenge/Solution modules)")
