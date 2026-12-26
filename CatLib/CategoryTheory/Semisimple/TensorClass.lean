/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Fusion

@[expose] public section
/-! # Multiplicity functions of tensor products -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Biproduct

variable {ι : Type w} [Fintype ι] (S : ι → C) [HasBiproduct S]

/-- The dimension of the space of morphisms into a finite biproduct is the sum of the
dimensions of the spaces of morphisms into the summands. -/
theorem finrank_hom_biproduct_eq_sum (W : C) [∀ i, Module.Finite k (W ⟶ S i)] :
    finrank k (W ⟶ ⨁ S) = ∑ i, finrank k (W ⟶ S i) := by
  let e : (W ⟶ ⨁ S) ≃ₗ[k] (∀ i, W ⟶ S i) :=
    { toFun := fun f i => f ≫ biproduct.π S i
      invFun := fun g => biproduct.lift g
      map_add' := fun f g => by ext i; simp
      map_smul' := fun r f => by ext i; simp
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext i; simp }
  rw [e.finrank_eq, finrank_pi_fintype]

end Biproduct

section Tensor

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*} [Fintype I] (V : I → C)

/-- **Multiplicities in a tensor product.** Assume the morphism formula
`finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B)` for all `A` and `B`.  If
`X` has a right dual and every `V b` has a left dual, then the dimension of `V j ⟶ X ⊗ Y` is the
sum over `a` and `b` of the product of the dimensions of `V a ⟶ X`, of `V b ⟶ Y` and of
`V j ⟶ V a ⊗ V b`. -/
theorem finrank_hom_tensor_eq_sum
    (hH : ∀ A B : C, finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B))
    (X Y : C) [HasRightDual X] [∀ b, HasLeftDual (V b)] (j : I) :
    finrank k (V j ⟶ X ⊗ Y)
      = ∑ a, ∑ b, finrank k (V a ⟶ X) * finrank k (V b ⟶ Y) * finrank k (V j ⟶ V a ⊗ V b) := by
  have h1 : ∀ Z : C, finrank k (Xᘁ ⊗ V j ⟶ Z) = finrank k (V j ⟶ X ⊗ Z) := fun Z =>
    (tensorLeftHomLinearEquiv (k := k) (V j) X Xᘁ Z).finrank_eq
  have h2 : ∀ (b : I) (Z : C),
      finrank k (V j ⊗ (ᘁ(V b) : C) ⟶ Z) = finrank k (V j ⟶ Z ⊗ V b) := fun b Z =>
    (tensorRightHomLinearEquiv (k := k) (V j) (ᘁ(V b)) (V b) Z).finrank_eq
  rw [← h1 Y, hH (Xᘁ ⊗ V j) Y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h1 (V b), ← h2 b X, hH (V j ⊗ (ᘁ(V b) : C)) X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h2 b (V a)]
  ring

end Tensor

end CategoryTheory.Semisimple
