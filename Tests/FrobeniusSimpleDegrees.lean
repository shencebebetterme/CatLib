/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:52:18 +08:00
-/
import CatLib.HopfAlgebra.FiniteModuleRep.SimpleDegrees
import Lean.Util.CollectAxioms

/-! Check that the field, algebra and simple module live in independent universes. -/

open CatLib CategoryTheory

universe u v w

example (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A] [FiniteDimensional k A]
    (V : Type w) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    (s : IsSimpleModule A V) :
    ∃ X : FiniteModuleRep k A, Simple X ∧ Module.finrank k V = Module.finrank k X.V :=
  FiniteModuleRep.simple_degree V s

open Lean in
run_cmd do
  for name in [``FiniteModuleRep.simple_degree, ``FiniteModuleRep.isOfFrobeniusType_of_degrees] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
