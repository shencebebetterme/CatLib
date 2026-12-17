/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:02:47 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Antipode
public import CatLib.HopfAlgebra.Radford.ModuleAlgebra

/-! # Equivariance of the antipode of Radford coinvariants -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra WithConv TensorProduct
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k A K : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A]
    [Semiring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)
local notation "B" => LinearMap.range (projection i π)

/-- The Radford action is the left adjoint action of the section. -/
theorem action_adjoint (h : K) {ι : Type*} (s : Repr k h ι) (b : B) :
    (action i π split h b).val = ∑ j ∈ s.index, i (s.left j) * b.val * i (antipode k (s.right j)) := by
  rw [action_apply, ← removeRight_coaction i π, map_mul, coaction_inclusion i π split,
    (mem_range_iff_coaction i π split b).mp b.property, ← s.eq, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.id_coe, id_eq, mul_one]
  rfl

include split in
theorem antipodeLift_inclusion_mul (h : K) {ι : Type*} (s : Repr k h ι) (a : A) :
    antipodeLift i π (i h * a) = ∑ j ∈ s.index,
      i (s.left j) * antipodeLift i π a * i (antipode k (s.right j)) := by
  let r := ℛ k a
  rw [antipodeLift_apply i π ((s.induced i).mul r), antipodeLift_apply i π r]
  simp only [Repr.mul_index, Repr.induced_index, Repr.mul_left, Repr.induced_left, Function.comp_apply,
    Repr.mul_right, Repr.induced_right, Finset.sum_product, map_mul, split, antipode_mul_antidistrib,
    Finset.mul_sum, Finset.sum_mul, antipode_bialgHom, mul_assoc]

/-- The braided antipode intertwines the action of K. -/
theorem coinvariantAntipode_action (h : K) (b : B) :
    coinvariantAntipode i π split (action i π split h b) =
      action i π split h (coinvariantAntipode i π split b) := by
  apply Subtype.ext
  let r := ℛ k h
  rw [coinvariantAntipode_apply, action_apply, antipodeLift_projection i π split,
    antipodeLift_inclusion_mul i π split h r, action_adjoint i π split h r, coinvariantAntipode_apply]

end CatLib.RadfordBiproduct

