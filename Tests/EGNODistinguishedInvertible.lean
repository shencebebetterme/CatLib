/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:16:16 +08:00
-/
import CatLib.TensorCategory.Distinguished.Invertible

open CategoryTheory MonoidalCategory CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] {D : C} (hD : IsDistinguishedObject D)

include hD

example (P X : C) [Projective P] :
    Module.finrank k ((Pᘁ : C) ⟶ X) = Module.finrank k (P ⟶ D ⊗ (Xᘁ : C)) :=
  hD.finrank_hom_dual k P X

include k in
example : IsTensorInvertible D := hD.isTensorInvertible k

#print axioms CatLib.FiniteTensorCategory.isIso_of_epi_of_fpDim_eq
#print axioms CatLib.IsDistinguishedObject.tensor_dual_class_of_projective_ranks
#print axioms CatLib.IsDistinguishedObject.finrank_hom_dual
#print axioms CatLib.IsDistinguishedObject.isTensorInvertible
