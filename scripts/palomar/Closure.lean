/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Lake.Check.Util
import all Lake.Load.Lean.Elab
import Lean.DeclarationRange
import Lean.Environment
import Lean.Parser.Module

/-! Read the project portion of the bundled Comparator's declaration graph. -/

open Lean

private def supportStatementEnd (env : Environment) (owner name : Name)
    (range : DeclarationRange) : IO Position := do
  let path := System.mkFilePath (owner.toString.splitOn ".") |>.addExtension "lean"
  let text ← IO.FS.readFile path
  let input := Parser.mkInputContext text path.toString
  let start := input.fileMap.ofPosition range.pos
  let stop := input.fileMap.ofPosition range.endPos
  let mut parseEnv := env
  for line in (text.splitOn "\n").take (range.pos.line - 1) do
    if let some scopes := line.dropPrefix? "open scoped " then
      for scope in scopes.toString.splitOn " " do
        parseEnv := Parser.parserExtension.activateScoped parseEnv scope.toName
  let (command, _, messages) := Parser.parseCommand input
    { env := parseEnv, options := {}, currNamespace := name.getPrefix } { pos := start } {}
  let decl := command[1]
  let signature := decl[2]
  let value := decl[3]
  unless !messages.hasErrors && command.isOfKind ``Parser.Command.declaration &&
      command.getTailPos? == some stop && decl.isOfKind ``Parser.Command.theorem &&
      decl[1][0].getId == .str .anonymous name.getString! &&
      signature.isOfKind ``Parser.Command.declSig &&
      value.isOfKind ``Parser.Command.declValSimple &&
      value[1].isOfKind ``Parser.Term.byTactic &&
      value[1].getTailPos? == value.getTailPos? do
    throw <| IO.userError (path.toString ++ ": unsupported proof layout for " ++
      name.toString ++ "; expected a direct := by proof")
  let some endPos := value[0].getTailPos?
    | throw <| IO.userError (path.toString ++ ": missing proof separator for " ++ name.toString)
  return input.fileMap.toPosition endPos

public def main (args : List String) : IO Unit := do
  let (modules, rest) := args.span (· != "--")
  let (targets, rest) := rest.drop 1 |>.span (· != "--")
  let roots := rest.drop 1
  let holes : NameSet := targets.foldl (fun s n => s.insert n.toName) {}
  initSearchPath (← findSysroot)
  let env ← Lake.importModulesUsingCache (modules.toArray.map fun m => { module := m.toName }) {} 0
  let mut pending := roots.toArray.map String.toName
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name
      | throw <| IO.userError ("Missing closure declaration " ++ name.toString)
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`EyringKramer).isPrefixOf owner do continue
    let refs := if holes.contains name then info.type.getUsedConstants else
      ((Lake.Check.runForUsedConsts info (fun n => modify (·.push n))) :
        StateM (Array Name) Unit).run #[] |>.2
    let projectRefs := refs.filter fun n =>
      (env.getModuleIdxFor? n).any fun i =>
        (`EyringKramer).isPrefixOf env.header.moduleNames[i.toNat]!
    let location ← match declRangeExt.find? env name (level := .server) with
      | none => pure "-"
      | some ranges => do
        let r := ranges.range
        let stop ← if holes.contains name && !(`EyringKramer.Frozen).isPrefixOf owner then
          supportStatementEnd env owner name r
        else pure r.endPos
        pure <| String.intercalate "," [toString r.pos.line, toString r.pos.column,
          toString stop.line, toString stop.column]
    IO.println (String.intercalate "\t" ([name.toString, owner.toString, location] ++
      projectRefs.toList.map Name.toString))
    pending := pending ++ projectRefs
