/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:41:50 +08:00
-/
import CatLib.FusionCategory.ProjectiveCentralizer

open CategoryTheory MonoidalCategory CatLib
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] (X Y : C) [Simple X] [Simple Y]

example : Centralizes X (Y ⊗ (Yᘁ : C)) ↔ Centralizes (X ⊗ (Xᘁ : C)) Y :=
  let h := projectivelyCentralizes_iff_centralizes_adjoint (k := k) X Y
  h.1.symm.trans h.2

#print axioms CatLib.projectivelyCentralizes_iff_centralizes_adjoint
#print axioms CatLib.hasScalarDoubleBraiding_of_centralizes_tensor

