/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:38:09 +08:00
-/
import Lean

/-! # Timings and internal imports for selected CatLib modules

Build the requested targets first. Run from the repository root, for example

    lake env lean --run scripts/measure_modules.lean CatLib.Classification.Invariant

Each timing covers a fresh Lean process and the writing of the specified module
to a temporary directory. The dependencies are already built. Count each imported
CatLib module once, even if a diamond or a meta import reaches it more than once.
-/

open Lean System

private def internalImports (file : FilePath) : IO (Std.HashSet Name) := do
  let (data, _) ← readModuleData file
  let mut names := ∅
  for item in data.imports do
    if (`CatLib).isPrefixOf item.module then
      names := names.insert item.module
  return names

private abbrev ImportCache := Std.HashMap Name (Std.HashSet Name)

/-- Traverse only imports in the project. Cache the edges across targets. -/
private def closure (roots : Std.HashSet Name) : StateT ImportCache IO Nat := do
  let mut seen := roots
  let mut todo := roots.toList
  while let name :: rest := todo do
    todo := rest
    let deps ← match (← get)[name]? with
      | some ds => pure ds
      | none => do
        let ds ← internalImports (← findOLean name)
        modify (·.insert name ds)
        pure ds
    for dep in deps do
      unless seen.contains dep do
        seen := seen.insert dep
        todo := dep :: todo
  return seen.size

private def compileModule (source output : FilePath) : IO Nat := do
  let start ← IO.monoMsNow
  let proc ← IO.Process.output {
    cmd := "lean"
    args := #["-j2", "-DautoImplicit=false", "-o", output.toString, source.toString] }
  let elapsed := (← IO.monoMsNow) - start
  if proc.exitCode != 0 then
    throw <| IO.userError s!"{source} failed\n{proc.stdout}{proc.stderr}"
  return elapsed

private def measureModule (dir : FilePath) (name : String) : StateT ImportCache IO Unit := do
  unless name.startsWith "CatLib." && (name.splitOn ".").all (fun s =>
      !s.isEmpty && !s.contains '/' && !s.contains '\\') do
    throw <| IO.userError s!"Expected a CatLib module name, got {name}"
  let source := FilePath.mk (name.replace "." "/" ++ ".lean")
  let output := dir / (name ++ ".olean")
  let a ← compileModule source output
  let b ← compileModule source output
  let c ← compileModule source output
  let direct ← internalImports output
  let total ← closure direct
  let median := a + b + c - min a (min b c) - max a (max b c)
  IO.println s!"{name}\t{direct.size}\t{total}\t{a}\t{b}\t{c}\t{median}"

def main (names : List String) : IO Unit := do
  if names.isEmpty then
    throw <| IO.userError "Pass one or more CatLib module names."
  initSearchPath (← findSysroot)
  IO.println "module\tdirect\ttransitive\trun1_ms\trun2_ms\trun3_ms\tmedian_ms"
  IO.FS.withTempDir fun dir => do
    (names.forM (measureModule dir)).run' ∅
