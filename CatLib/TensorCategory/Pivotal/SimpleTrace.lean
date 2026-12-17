/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.DualTrace

public import CatLib.TensorCategory.Pivotal.SemisimpleTraces

/-! # Nonzero quantum dimensions of simple lifts -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

include k in
/-- The quantum trace of any isomorphism from a simple object to its double dual is
nonzero. The evaluation after whiskering with the isomorphism splits, and the space
of maps from the unit into the coevaluation target has dimension one. -/
theorem simple_leftQuantumTrace_ne_zero (X : C) [Simple X] (e : X ≅ (doubleDual C).obj X) :
    leftQuantumTrace e.hom ≠ 0 :=
  leftQuantumTrace_ne_zero_of_semisimple k (IsMultifusionCategory.semisimple (k := k)) e

end CatLib.FusionCenter
