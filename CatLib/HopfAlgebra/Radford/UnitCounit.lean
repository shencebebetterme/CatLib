/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:01:16 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.ComoduleAlgebra

/-! # Unit and counit of the Radford coinvariants -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k A K : Type*} [Field k] [Ring A] [Bialgebra k A]
    [Ring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)
local notation "B" => rangeAlgebra i π split
local notation "q" => LinearMap.rangeRestrict (projection i π)

theorem projectedComul_one :
    projectedComul i π (1 : A) = (1 : B) ⊗ₜ[k] (1 : B) := by
  change TensorProduct.map (project i π split) (project i π split) (comul 1) = _
  rw [Bialgebra.comul_one]
  change project i π split (1 : B).val ⊗ₜ[k] project i π split (1 : B).val = _
  rw [project_coinvariant]

/-- The Hopf projection of a coinvariant is its counit times the unit. -/
theorem inclusion_counit_coinvariant (b : B) : π b.val = algebraMap k K (counit b.val) := by
  let L := (TensorProduct.lid k K).toLinearMap ∘ₗ (counit (R := k) (A := A)).rTensor K
  have nat (t : A ⊗[k] A) : L (TensorProduct.map LinearMap.id π.toLinearMap t) =
      π (TensorProduct.lid k A (counit.rTensor A t)) := by
    induction t with
    | tmul x y => exact (π.toLinearMap.map_smul _ _).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  have e := congrArg L ((mem_range_iff_coaction i π split b.val).mp b.property)
  rw [coaction_apply, nat, rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at e
  exact e.trans (Algebra.smul_def _ _ |>.trans (mul_one _))

/-- The counit is a morphism from the coinvariants to the trivial K-comodule. -/
theorem counit_colinear (b : B) :
    (counit (R := k) ∘ₗ (projection i π).range.subtype).lTensor K (projectedCoaction i π b) =
      (1 : K) ⊗ₜ[k] counit (R := k) b.val := by
  let εB := counit (R := k) ∘ₗ (projection i π).range.subtype
  have nat (t : A ⊗[k] A) : εB.lTensor K (TensorProduct.map π.toLinearMap (q) t) =
      π.toLinearMap.rTensor k (counit.lTensor A t) := by
    induction t with
    | tmul x y => exact congrArg (π x ⊗ₜ[k] ·) (counit_projection i π split y)
    | add x y hx hy => simp only [map_add, hx, hy]
  change εB.lTensor K (TensorProduct.map π.toLinearMap (q) (comul b.val)) = _
  rw [nat, lTensor_counit_comul, LinearMap.rTensor_tmul]
  change π b.val ⊗ₜ[k] (1 : k) = _
  rw [inclusion_counit_coinvariant i π split]
  exact (TensorProduct.rid k K).injective (by simp [Algebra.smul_def])

end CatLib.RadfordBiproduct

