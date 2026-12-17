/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:42:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Coideal
public import CatLib.HopfAlgebra.FiniteComodule

/-! # The left coaction on Radford coinvariants (EGNO 8.25.3) -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct RingTheory.LinearMap
variable {k A K : Type*} [Field k] [Ring A] [Bialgebra k A]
    [Ring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)
local notation "p" => projection i π
local notation "B" => LinearMap.range (projection i π)
local notation "q" => LinearMap.rangeRestrict (projection i π)

/-- The left K-coaction obtained by applying π and corestricting the
second leg of the coproduct of A. -/
def projectedCoaction : B →ₗ[k] K ⊗[k] B :=
  TensorProduct.map π.toLinearMap (q) ∘ₗ comul ∘ₗ (B).subtype

/-- Coinvariants form a left comodule in arbitrary vector-space dimension. -/
def leftCoaction : LeftCoaction k K B where
  coact := projectedCoaction i π
  coassoc := by
    ext1 b
    let left := projectedCoaction i π
    have outer (t : A ⊗[k] A) : comul.rTensor B (TensorProduct.map π.toLinearMap (q) t) =
        TensorProduct.map (TensorProduct.map π.toLinearMap π.toLinearMap) (q) (comul.rTensor A t) := by
      induction t with
      | tmul x y =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul]
        exact congrArg (· ⊗ₜ[k] (q) y) (CoalgHomClass.map_comp_comul_apply π x).symm
      | add x y hx hy => simp only [map_add,hx,hy]
    have inner (t : A ⊗[k] A) : left.lTensor K (TensorProduct.map π.toLinearMap (q) t) =
        TensorProduct.map π.toLinearMap (TensorProduct.map π.toLinearMap (q))
          (comul.lTensor A ((p).lTensor A t)) := by
      induction t with
      | tmul x y => rfl
      | add x y hx hy => simp only [map_add,hx,hy]
    change left.lTensor K (TensorProduct.map π.toLinearMap (q) (comul b.val)) =
      TensorProduct.assoc k K K B (comul.rTensor B (TensorProduct.map π.toLinearMap (q) (comul b.val)))
    rw [inner, coinvariants_leftCoideal i π split, outer, ← TensorProduct.map_map_assoc, coassoc_apply]
  counit := by
    ext1 b
    have nat (t : A ⊗[k] A) : counit.rTensor B (TensorProduct.map π.toLinearMap (q) t) =
        (q).lTensor k (counit.rTensor A t) := by
      induction t with
      | tmul x y => exact congrArg (· ⊗ₜ[k] (q) y) (CoalgHomClass.counit_comp_apply π x)
      | add x y hx hy => simp only [map_add,hx,hy]
    change counit.rTensor B (TensorProduct.map π.toLinearMap (q) (comul b.val)) = 1 ⊗ₜ[k] b
    rw [nat, rTensor_counit_comul, LinearMap.lTensor_tmul]
    exact congrArg ((1 : k) ⊗ₜ[k] ·) (Subtype.ext
      (projection_of_coinvariant i π ((mem_range_iff_coaction i π split b).mp b.property)))

end CatLib.RadfordBiproduct

