/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:59:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.YetterDrinfeld
public import CatLib.HopfAlgebra.Radford.Coalgebra
public import CatLib.HopfAlgebra.YetterDrinfeld.BraidedHopfAlgebra

/-! # The Radford coproduct is a morphism of left K-comodules -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct RingTheory.LinearMap

variable {k A K : Type*} [Field k] [Ring A] [Bialgebra k A]
    [Ring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)
local notation "B" => LinearMap.range (projection i π)
local notation "p" => projection i π
local notation "q" => LinearMap.rangeRestrict (projection i π)
local notation "δB" => projectedCoaction i π
local notation "R" => TensorProduct.lift (LinearMap.flip (YetterDrinfeld.rightMul k K B))

/-- Left coaction on B ⊗ B with the two coefficients multiplied in their original order. -/
def tensorCoaction : B ⊗[k] B →ₗ[k] K ⊗[k] (B ⊗[k] B) :=
  YetterDrinfeld.diagonalCoaction k K (δB)

include split in
private theorem coefficient_reconstruct (a : A) :
    (R) (TensorProduct.map ((δB) ∘ₗ (q)) π.toLinearMap (comul a)) = coefficient i π a := by
  have nat (t : B ⊗[k] K) : (R) ((δB).rTensor K t) = coefficient i π (multiply i π t) := by
    induction t with
    | tmul b h => exact (coefficient_mul_inclusion i π split b h).symm
    | add u v hu hv => simp only [map_add, hu, hv]
  have e := nat (decompose i π a)
  rw [multiply_decompose] at e
  refine Eq.trans ?_ e
  apply congrArg (R)
  change _ = (δB).rTensor K (TensorProduct.map (q) π.toLinearMap (comul a))
  rw [LinearMap.rTensor_def, TensorProduct.map_map]
  rfl

include split in
/-- The Radford coproduct is colinear for the tensor coaction. -/
theorem projectedComul_colinear (b : B) :
    tensorCoaction i π (projectedComul i π b.val) =
      (projectedComul i π ∘ₗ (B).subtype).lTensor K ((δB) b) := by
  let L := (δB) ∘ₗ (q)
  have inner (t : A ⊗[k] A) :
      TensorProduct.map (δB) (δB) (TensorProduct.map (q) (q) t) =
        TensorProduct.map L (TensorProduct.map π.toLinearMap (q)) (comul.lTensor A ((p).lTensor A t)) := by
    induction t with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have outer (t : A ⊗[k] A) :
      (R).rTensor B (TensorProduct.map (TensorProduct.map L π.toLinearMap) (q) (comul.rTensor A t)) =
        TensorProduct.map (coefficient i π) (q) t := by
    induction t with
    | tmul x y => exact congrArg (· ⊗ₜ[k] (q) y) (coefficient_reconstruct i π split x)
    | add x y hx hy => simp only [map_add, hx, hy]
  have first (t : A ⊗[k] A) :
      TensorProduct.map (coefficient i π) (q) t =
        TensorProduct.map (TensorProduct.map π.toLinearMap (q)) (q) (comul.rTensor A t) := by
    induction t with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have last (t : A ⊗[k] A) :
      (projectedComul i π ∘ₗ (B).subtype).lTensor K (TensorProduct.map π.toLinearMap (q) t) =
        TensorProduct.map π.toLinearMap (TensorProduct.map (q) (q)) (comul.lTensor A ((p).lTensor A t)) := by
    induction t with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  change TensorProduct.assoc k K B B ((R).rTensor B ((TensorProduct.assoc k (K ⊗[k] B) K B).symm
    (TensorProduct.map (δB) (δB) (TensorProduct.map (q) (q) (comul b.val))))) = _
  rw [inner, coinvariants_leftCoideal i π split, ← coassoc_apply, TensorProduct.map_map_assoc,
    LinearEquiv.symm_apply_apply, outer, first, ← TensorProduct.map_map_assoc, coassoc_apply]
  exact ((last (comul b.val)).trans (by rw [coinvariants_leftCoideal i π split])).symm

end CatLib.RadfordBiproduct

