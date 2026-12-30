/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:58:58 +08:00
-/
import Lean

/-! # A private import cache for legacy Lean files

A legacy file loading Mathlib and the full upstream Langlands theorem
can hit the Linux per-process limit on memory mappings. For such a
build we use Lean's serialization API to write the full private data
and IR of each Mathlib module in one file, outside both checkouts.
Compare every constant, including its type and optional proof term,
after reloading it. Only legacy clients may use this cache.
-/

open Lean System

def packOne (src dest : FilePath) (mod : Name) : IO Unit := do
  let path := FilePath.mk (mod.toString.replace "." "/")
  let orig := (src / path).withExtension "olean"
  let out := (dest / path).withExtension "olean"
  let ds ← readModuleDataParts #[orig, orig.addExtension "server", orig.addExtension "private"]
  let ir ← readModuleDataParts #[orig.withExtension "ir.sig", orig.withExtension "ir"]
  let some (source,_) := ds.back? | throw <| IO.userError s!"No data for {mod}"
  let some (code,_) := ir.back? | throw <| IO.userError s!"No IR for {mod}"
  -- In a split module the interpreter reads its own extension entries.
  let entries := source.entries.filter fun e => !code.entries.any (·.1 == e.1)
  let packed := { source with
    isModule := false
    entries := entries ++ code.entries
    extraConstNames := code.extraConstNames }
  if let some dir := out.parent then IO.FS.createDirAll dir
  saveModuleData out mod packed
  let (copy,_) ← readModuleData out
  unless copy.constNames == source.constNames && copy.constants == source.constants &&
      copy.imports == source.imports &&
      copy.constants.map (·.value? true) == source.constants.map (·.value? true) do
    throw <| IO.userError s!"Declaration mismatch at {mod}"

def main : List String → IO Unit
  | src :: dest :: names => names.forM fun n => packOne src dest n.toName
  | _ => throw <| IO.userError "expected source, destination and module names"
