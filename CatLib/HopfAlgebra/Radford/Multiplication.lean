/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:19:00 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.NormalForm

/-! # The Radford action and the product in normal form (EGNO 8.25.3) -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct RingTheory.LinearMap
variable {k A K : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
    [Semiring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)

include split in
/-- Right factors may be projected before applying the projection to the product. -/
theorem projection_mul_projection (a b : A) :
    projection i π (a * projection i π b) = projection i π (a * b) := by
  obtain ⟨z,rfl⟩ := multiply_surjective i π b
  induction z with
  | tmul b h =>
    have fix := projection_of_coinvariant i π ((mem_range_iff_coaction i π split b).mp b.property)
    rw [multiply_tmul, projection_mul_inclusion i π split, fix, Algebra.mul_smul_comm, map_smul,
      ← mul_assoc, projection_mul_inclusion i π split]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- Action of K on the coinvariants by multiplication followed by projection. -/
def action : K →ₐ[k] Module.End k (projection i π).range :=
  AlgHom.ofLinearMap
    (((LinearMap.mul k A).compl₁₂ i.toLinearMap (projection i π).range.subtype).compr₂
      (projection i π).rangeRestrict)
    (by ext1 b; apply Subtype.ext; change projection i π (i 1 * b.val) = b.val
        rw [map_one, one_mul]
        exact projection_of_coinvariant i π ((mem_range_iff_coaction i π split b).mp b.property))
    (fun h l => by
      ext1 b
      apply Subtype.ext
      change projection i π (i (h*l) * b.val) = projection i π (i h * projection i π (i l * b.val))
      rw [map_mul i, mul_assoc, projection_mul_projection i π split])

@[simp] theorem action_apply (h : K) (b : (projection i π).range) :
    (action i π split h b).val = projection i π (i h * b.val) := rfl

/-- Coproduct expansion of the cross relation in the normal form algebra. -/
theorem cross_relation (h : K) {ι : Type*} (s : Repr k h ι) (c : (projection i π).range) :
    i h * c.val = ∑ j ∈ s.index, ((action i π split (s.left j) c).val * i (s.right j)) := by
  have hc := (mem_range_iff_coaction i π split c).mp c.property
  have eq := (multiply_decompose i π (i h * c.val)).symm
  rw [decompose_eq, map_mul, coaction_inclusion i π split, hc, ← s.eq, map_sum,
    Finset.sum_mul, map_sum, map_sum] at eq
  simp only [action_apply]
  simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    LinearMap.rTensor_tmul, multiply_tmul] at eq
  exact eq.trans (Finset.sum_congr rfl fun j _ => by rfl)

/-- Multiplication transported to coinvariants tensored with K is the smash product. -/
theorem normalForm_mul (b c : (projection i π).range) (h l : K) {ι : Type*} (s : Repr k h ι) :
    normalEquiv i π split (b ⊗ₜ[k] h) * normalEquiv i π split (c ⊗ₜ[k] l) =
      ∑ j ∈ s.index, (b.val * (action i π split (s.left j) c).val) * i (s.right j * l) := by
  rw [normalEquiv_tmul, normalEquiv_tmul, ← mul_assoc, mul_assoc b.val (i h) c.val,
    cross_relation i π split h s c, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; simp only [mul_assoc]

end CatLib.RadfordBiproduct

