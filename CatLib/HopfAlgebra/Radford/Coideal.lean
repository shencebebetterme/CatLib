/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:40:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.NormalForm

/-! # The Radford subalgebra is a left coideal (EGNO 8.25.3) -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct RingTheory.LinearMap
variable {k A K : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
    [Semiring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)

/-- Applying the projection in the right leg of Δ amounts to first
applying the right K-coaction and then removing its last leg with S. -/
theorem comul_projection_right (a : A) :
    (projection i π).lTensor A (comul a) =
      (removeRight i).lTensor A ((TensorProduct.assoc k A A K) (comul.rTensor K (coaction π a))) := by
  let u := TensorProduct.map (LinearMap.id (R := k) (M := A)) π.toLinearMap
  have first (t : A ⊗[k] A) :
      comul.rTensor K (u t) = TensorProduct.map LinearMap.id π.toLinearMap (comul.rTensor A t) := by
    induction t with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  have second (t : A ⊗[k] A) :
      (removeRight i).lTensor A (u.lTensor A (comul.lTensor A t)) = (projection i π).lTensor A t := by
    induction t with
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul]
      exact congrArg (x ⊗ₜ[k] ·) (removeRight_coaction i π y)
    | add x y hx hy => simp only [map_add,hx,hy]
  rw [coaction_apply, first]
  have e := TensorProduct.map_map_assoc (LinearMap.id (R := k) (M := A))
    (LinearMap.id (R := k) (M := A)) π.toLinearMap (comul.rTensor A (comul a))
  rw [coassoc_apply, TensorProduct.map_id] at e
  change _ = (removeRight i).lTensor A ((TensorProduct.assoc k A A K) (TensorProduct.map _ _ _))
  rw [← e]
  exact (second (comul a)).symm

include split in
/-- The second factor of the coproduct of a coinvariant is coinvariant. -/
theorem coinvariants_leftCoideal (b : (projection i π).range) :
    (projection i π).lTensor A (comul b.val) = comul b.val := by
  rw [comul_projection_right, (mem_range_iff_coaction i π split b).mp b.property, LinearMap.rTensor_tmul]
  generalize comul (R := k) b.val = t
  induction t with
  | tmul x y =>
    change x ⊗ₜ[k] (y * i (antipode k (1 : K))) = x ⊗ₜ[k] y
    rw [antipode_one, map_one, mul_one]
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]

end CatLib.RadfordBiproduct

