/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The matrix of a half-braiding at a one-dimensional graded vector space.
-/
public import Canon.Lemmas.DrinfeldCenter.ToricSimples
public import Canon.Lemmas.TensorCat.VecG.Fusion
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.Tactic.Abel

@[expose] public section
/-! # The matrix of a half-braiding at a line -/

universe u v₁ v₂

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology DrinfeldCenter

variable {k : Type u} [CommRing k] {G : Type v₂} [CommGroup G]

/-- The matrix of a composite through a tensor product, as a double sum. -/
theorem mat_comp_tensor_apply {H : Type v₁} [Group H] {ω : mulCocycles₃ H kˣ} {W Z : VecG k ω}
    (A B : VecG k ω) (f : W ⟶ A ⊗ B) (g : A ⊗ B ⟶ Z) (w : W.ι) (z : Z.ι) :
    mat (f ≫ g) w z = ∑ a : A.ι, ∑ b : B.ι, mat f w (a, b) * mat g (a, b) z := by
  rw [mat_comp_apply]
  exact Fintype.sum_prod_type _

/-- The matrix of a composite through a triple tensor product, as a triple sum. -/
theorem mat_comp_tensor₃_apply {H : Type v₁} [Group H] {ω : mulCocycles₃ H kˣ}
    {W Z : VecG k ω} (A B C : VecG k ω) (f : W ⟶ (A ⊗ B) ⊗ C) (g : (A ⊗ B) ⊗ C ⟶ Z) (w : W.ι)
    (z : Z.ι) :
    mat (f ≫ g) w z =
      ∑ a : A.ι, ∑ b : B.ι, ∑ c : C.ι, mat f w ((a, b), c) * mat g ((a, b), c) z := by
  rw [mat_comp_apply]
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_prod_type _)

end VecG

end TensorCat
