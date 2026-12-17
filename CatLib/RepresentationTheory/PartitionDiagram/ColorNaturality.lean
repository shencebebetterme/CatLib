/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:29:39 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.ColorTensor

/-! # Compatibility of evaluation with tensor products and reindexing -/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory
open scoped TensorProduct Classical Matrix
set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k] (n : ℕ)
    {A B C D : Row (n:k)}

theorem relabel_apply (e : A ≃ B) (v : (A → Fin n) → k) (y : B → Fin n) :
    (v ᵥ* evaluate k n (relabel e)) y = v (y ∘ e) := by
  unfold relabel diagram
  erw [evaluate_single, one_smul]
  simp [Matrix.vecMul, dotProduct, matrix_graph]

theorem combine_natural (f : A ⟶ B) (g : C ⟶ D)
    (v : (A → Fin n) → k) (w : (C → Fin n) → k) :
    combine k n B D ((v ᵥ* evaluate k n f) ⊗ₜ[k] (w ᵥ* evaluate k n g)) =
      combine k n A C (v ⊗ₜ[k] w) ᵥ* evaluate k n (juxtapose f g) := by
  funext z
  rw [combine_tmul]
  change (∑ x, v x * evaluate k n f x (z ∘ Sum.inl)) *
      (∑ y, w y * evaluate k n g y (z ∘ Sum.inr)) =
    ∑ u : A ⊕ C → Fin n, combine k n A C (v ⊗ₜ[k] w) u * evaluate k n (juxtapose f g) u z
  rw [← (Equiv.sumArrowEquivProdArrow A C (Fin n)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  erw [combine_tmul, evaluate_parallel]
  exact mul_mul_mul_comm _ _ _ _

theorem tensor_natural (f : A ⟶ B) (g : C ⟶ D) :
    ((specialize k n).map f ⊗ₘ (specialize k n).map g) ≫ (combineIso k n B D).hom =
      (combineIso k n A C).hom ≫ (specialize k n).map (f ⊗ₘ g) := by
  apply Action.Hom.ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro v w
  refine (combine_natural k n f g v w).trans ?_
  let value (s : Fintype (A ⊕ C → Fin n)) : (B ⊕ D → Fin n) → k :=
    letI := s
    combine k n A C (v ⊗ₜ[k] w) ᵥ* evaluate k n (juxtapose f g)
  exact congrArg value (Subsingleton.elim
    (inferInstance : Fintype (A ⊕ C → Fin n))
    (inferInstance : Fintype ((A ⊗ C).carrier → Fin n)))

end CatLib.PartitionDiagram
