/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:11:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Coinvariants

/-! # Multiplication identifies Radford coinvariants tensored with K with A -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra WithConv TensorProduct
open scoped TensorProduct RingTheory.LinearMap
variable {k A K : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring K] [HopfAlgebra k K]
    (i : K →ₐc[k] A) (π : A →ₐc[k] K) (split : ∀ h : K, π (i h) = h)

/-- The subalgebra of right coinvariants is an equalizer of algebra maps. -/
def coinvariants : Subalgebra k A := (coaction π).equalizer Algebra.TensorProduct.includeLeft

include split in
/-- The underlying linear subspace of the coinvariant algebra is p(A). -/
theorem coinvariants_toSubmodule : (coinvariants π).toSubmodule = (projection i π).range :=
  SetLike.ext fun a => (mem_range_iff_coaction i π split a).symm

/-- Apply the projection in the first tensor factor of the coaction. -/
theorem decompose_eq (a : A) : decompose i π a = (projection i π).rangeRestrict.rTensor K (coaction π a) := by
  rw [coaction_apply]
  change TensorProduct.map _ _ (comul a) = _
  generalize comul (R := k) a = t
  induction t with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

include split in
/-- Decomposing the normal product b i(h) recovers the pure tensor b ⊗ h. -/
theorem decompose_mul (b : (projection i π).range) (h : K) :
    decompose i π (b.val * i h) = b ⊗ₜ[k] h := by
  let p := projection i π
  have hb := (mem_range_iff_coaction i π split b).mp b.property
  have unit : p b = b := projection_of_coinvariant i π hb
  have part (t : K) : p.rangeRestrict (b.val * i t) = counit (R := k) t • b := by
    apply Subtype.ext
    exact (projection_mul_inclusion i π split b t).trans (congrArg (counit (R := k) t • ·) unit)
  let s := ℛ k h
  rw [decompose_eq, map_mul, hb, coaction_inclusion i π split, ← s.eq, map_sum, Finset.mul_sum, map_sum]
  change (∑ j ∈ s.index, p.rangeRestrict.rTensor K
    ((b.val ⊗ₜ[k] (1 : K)) * (i (s.left j) ⊗ₜ[k] s.right j))) = _
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul, part,
    TensorProduct.smul_tmul]
  rw [← TensorProduct.tmul_sum, sum_counit_smul]

include split in
/-- The two linear maps are mutual inverses for arbitrary algebra dimensions. -/
theorem decompose_multiply (z : (projection i π).range ⊗[k] K) :
    decompose i π (multiply i π z) = z := by
  induction z with
  | tmul b h => exact decompose_mul i π split b h
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The normal form bijection p(A) ⊗ K ≃ A in EGNO 8.25.3. -/
def normalEquiv : (projection i π).range ⊗[k] K ≃ₗ[k] A :=
  LinearEquiv.ofLinearMap (multiply i π) (decompose i π)
    (LinearMap.ext (multiply_decompose i π)) (LinearMap.ext (decompose_multiply i π split))

@[simp] theorem normalEquiv_tmul (b : (projection i π).range) (h : K) :
    normalEquiv i π split (b ⊗ₜ[k] h) = b.val * i h := rfl

end CatLib.RadfordBiproduct

