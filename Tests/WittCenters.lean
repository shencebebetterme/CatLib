/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:48:38 +08:00
-/
import CatLib.Witt

/-! # Detecting centers and comparing Witt classes using Lagrangian algebras -/

noncomputable section
open CategoryTheory CatLib CatLib.Witt
universe u
attribute [local instance] DeligneTensorProduct.fusionProductCategory
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X Y : Model k)

example : IsCenter X ↔ ∃ A : Mon X.C, IsLagrangianAlgebra k A.X :=
  isCenter_iff_hasLagrangian X

example (h : IsCenter X) : classOf X = 0 := h.class_eq_zero

example (A : Mon (X.tensor Y.reverse).C) (h : IsLagrangianAlgebra k A.X) :
    classOf X = classOf Y := class_eq_of_lagrangian_product X Y ⟨A,h⟩

#print axioms Witt.isCenter_iff_hasLagrangian
#print axioms Witt.class_eq_of_lagrangian_product
