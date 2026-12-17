/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:04:35 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Antipode
public import CatLib.HopfAlgebra.Radford.ComoduleAlgebra

/-! # Colinearity of the antipode of Radford coinvariants -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra WithConv TensorProduct
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k A K : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring K] [HopfAlgebra k K]
    (i : K →ₐc[k] A) (π : A →ₐc[k] K) (split : ∀ h : K, π (i h) = h)
local notation "B" => rangeAlgebra i π split
local notation "T" => antipodeLift i π
local notation "q" => LinearMap.rangeRestrict (projection i π)
local notation "l" => (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A)
local notation "r" => (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)

include split in
private theorem ambient_antipodeLift (b : B) :
    ambientLeftCoaction π ((T) b.val) = TensorProduct.map π.toLinearMap (T) (comul b.val) := by
  let L := (l).convPostcomp (C := A)
  let R := (r).convPostcomp (C := A)
  let D := (ambientLeftCoaction π).convPostcomp (C := A)
  let f := toConv (i.toLinearMap ∘ₗ π.toLinearMap)
  let s := toConv (antipode k (A := A))
  let v := toConv π.toLinearMap
  let w := toConv (antipode k ∘ₗ π.toLinearMap)
  have df : D f = L v * R f := by
    ext x
    let u := ℛ k x
    rw [u.convMul_apply]
    change TensorProduct.map π.toLinearMap LinearMap.id (comul ((i.comp π) x)) =
      ∑ j ∈ u.index, ((π (u.left j)) ⊗ₜ[k] (1 : A)) * ((1 : K) ⊗ₜ[k] i (π (u.right j)))
    rw [← (u.induced (i.comp π)).eq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change π (i (π (u.left j))) ⊗ₜ[k] i (π (u.right j)) = _
    rw [split, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have ds : D s = R s * L w := by
    ext x
    let u := ℛ k x
    rw [u.convMul_apply]
    change TensorProduct.map π.toLinearMap LinearMap.id (comul (antipode k x)) =
      ∑ j ∈ u.index, ((1 : K) ⊗ₜ[k] antipode k (u.left j)) * (antipode k (π (u.right j)) ⊗ₜ[k] (1 : A))
    have hc := LinearMap.congr_fun (comul_antipode_reverse (k := k) (H := A)) x
    change comul (antipode k x) = TensorProduct.map _ _ (TensorProduct.comm k A A (comul x)) at hc
    rw [hc, ← u.eq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change π (antipode k (u.right j)) ⊗ₜ[k] antipode k (u.left j) = _
    rw [← antipode_bialgHom, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  let F := L v * R (toConv (T))
  have all : D (toConv (T)) = F * L w := by
    change D (f * s) = (L v * R (f * s)) * L w
    rw [map_mul, df, ds, map_mul]
    simp only [mul_assoc]
  let M := LinearMap.mul' k (K ⊗[k] A) ∘ₗ TensorProduct.map F.ofConv ((l).toLinearMap ∘ₗ antipode k)
  have expand : (F * L w).ofConv b.val = M (coaction π b.val) := by
    let u := ℛ k b.val
    rw [u.convMul_apply, coaction_apply, ← u.eq, map_sum, map_sum]
    rfl
  have discard : (F * L w).ofConv b.val = F.ofConv b.val := by
    rw [expand, (mem_range_iff_coaction i π split b).mp b.property]
    change F.ofConv b.val * (l) (antipode k 1) = _
    rw [antipode_one, map_one, mul_one]
  refine (congrArg (fun z : WithConv (A →ₗ[k] K ⊗[k] A) => z.ofConv b.val) all).trans (discard.trans ?_)
  let u := ℛ k b.val
  change (L v * R (toConv (T))).ofConv b.val = _
  rw [u.convMul_apply, ← u.eq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((π (u.left j)) ⊗ₜ[k] (1 : A)) * ((1 : K) ⊗ₜ[k] (T) (u.right j)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

/-- The braided antipode also intertwines the left K-coaction. -/
theorem coinvariantAntipode_colinear (b : B) :
    projectedCoaction i π (coinvariantAntipode i π split b) =
      (coinvariantAntipode i π split).lTensor K (projectedCoaction i π b) := by
  let j := (rangeAlgebra i π split).val
  let inc := Algebra.TensorProduct.map (AlgHom.id k K) j
  have recover (t : A ⊗[k] A) :
      inc ((coinvariantAntipode i π split).lTensor K (TensorProduct.map π.toLinearMap (q) t)) =
        TensorProduct.map π.toLinearMap (T) t := by
    induction t with
    | tmul x y => exact congrArg (π x ⊗ₜ[k] ·) (antipodeLift_projection i π split y)
    | add x y hx hy => simp only [map_add, hx, hy]
  apply include_injective i π split
  exact (include_projectedCoaction i π split (coinvariantAntipode i π split b)).trans
    ((ambient_antipodeLift i π split b).trans (recover _).symm)

end CatLib.RadfordBiproduct

