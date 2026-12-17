/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:03:10 +08:00
-/
import CatLib.TensorCategory.PointedChevalley
import CatLib.TensorCategory.Semisimple.TensorUnitEnd

/-! # Tests of EGNO 1.5.7, 4.3.1–2, 4.3.8 and 4.12.4 -/

open CategoryTheory Limits MonoidalCategory CatLib
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k C : Type*} [Field k] [Category* C] [Abelian C]

example {X : C} (h : HasFiniteLength X) :
    ∃ (n : ℕ) (V : Fin n → C), (∀ i, Indecomposable (V i)) ∧ Nonempty (X ≅ ⨁ V) :=
  h.exists_indecomposable_decomposition

variable [MonoidalCategory C]

example (h : HasFiniteLength (𝟙_ C)) :
    ∃ (n : ℕ) (V : Fin n → C), (∀ i, Indecomposable (V i)) ∧
      Pairwise (fun i j => ¬ Nonempty (V i ≅ V j)) ∧ Nonempty (𝟙_ C ≅ ⨁ V) :=
  h.tensorUnit_decomposition

variable [MonoidalPreadditive C] [Linear k C]

section
variable [MultiringCategory k C]
include k

example : IsSemisimpleRing (End (𝟙_ C)) :=
  MultiringCategory.isSemisimpleRing_end_tensorUnit k

example [IsAlgClosed k] : ∃ n : ℕ, Nonempty (End (𝟙_ C) ≃ₐ[k] (Fin n → k)) :=
  MultiringCategory.exists_end_tensorUnit_algEquiv_pi k

example [RightRigidCategory C] :
    ∃ (n : ℕ) (V : Fin n → C), (∀ i, Simple (V i)) ∧
      Pairwise (fun i j => ¬ Nonempty (V i ≅ V j)) ∧ Nonempty (𝟙_ C ≅ ⨁ V) :=
  MultiringCategory.tensorUnit_decomposition k

end

include k in
example [RigidCategory C] [IsTensorCategory k C] (p : IsPointedTensorCategory (C := C)) :
    HasChevalleyProperty (C := C) :=
  p.hasChevalleyProperty k

#print axioms HasFiniteLength.exists_indecomposable_decomposition
#print axioms HasFiniteLength.tensorUnit_decomposition
#print axioms MultiringCategory.isReduced_end_tensorUnit
#print axioms MultiringCategory.isSemisimpleRing_end_tensorUnit
#print axioms MultiringCategory.exists_end_tensorUnit_algEquiv_pi
#print axioms MultiringCategory.tensorUnit_decomposition
#print axioms RingCategory.simpleUnit
#print axioms IsFiniteSemisimple.subquotient
#print axioms IsPointedTensorCategory.hasChevalleyProperty
#print axioms PointedTensorCategory.hasChevalleyProperty
