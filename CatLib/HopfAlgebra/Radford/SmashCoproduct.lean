/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:47:34 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Coalgebra
public import CatLib.HopfAlgebra.Radford.LeftCoaction

/-! # The coproduct in Radford normal form (EGNO 8.25.3) -/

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

/-- Insert the coefficient of the left coaction into the first factor in the normal product. -/
def insertCoefficient : B ⊗[k] (K ⊗[k] B) →ₗ[k] A ⊗[k] A :=
  TensorProduct.map (multiply i π) (B).subtype ∘ₗ (TensorProduct.assoc k B K B).symm.toLinearMap

@[simp] theorem insertCoefficient_tmul (b : B) (h : K) (c : B) :
    insertCoefficient i π (b ⊗ₜ[k] (h ⊗ₜ[k] c)) = (b.val * i h) ⊗ₜ[k] c.val := rfl

include split in
/-- The ambient coproduct of a coinvariant is the smash coproduct:
`Δ(b) = ∑ b₁ i((b₂)₋₁) ⊗ (b₂)₀`, using the projected coproduct and left coaction on B. -/
theorem comul_coinvariant (b : B) :
    comul (R := k) b.val = insertCoefficient i π
      ((projectedCoaction i π).lTensor B (projectedComul i π b.val)) := by
  have corestrict (t : A ⊗[k] A) :
      (projectedCoaction i π).lTensor B (TensorProduct.map (q) (q) t) =
        TensorProduct.map (q) (TensorProduct.map π.toLinearMap (q)) (comul.lTensor A ((p).lTensor A t)) := by
    induction t with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have multiply_first (t : A ⊗[k] A) :
      TensorProduct.map (multiply i π) (B).subtype
        (TensorProduct.map (TensorProduct.map (q) π.toLinearMap) (q) (comul.rTensor A t)) =
        (p).lTensor A t := by
    induction t with
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[k] (p) y) (multiply_decompose i π x)
    | add x y hx hy => simp only [map_add, hx, hy]
  change _ = insertCoefficient i π
    ((projectedCoaction i π).lTensor B (TensorProduct.map (q) (q) (comul b.val)))
  rw [corestrict, coinvariants_leftCoideal i π split, ← coassoc_apply, TensorProduct.map_map_assoc]
  unfold insertCoefficient
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, multiply_first,
    coinvariants_leftCoideal i π split]

/-- The coproduct on all normal products is determined by the smash coproduct on B
and the ordinary coproduct on K. -/
theorem normalForm_comul (b : B) (h : K) :
    comul (R := k) (normalEquiv i π split (b ⊗ₜ[k] h)) = insertCoefficient i π
      ((projectedCoaction i π).lTensor B (projectedComul i π b.val)) *
        TensorProduct.map i.toLinearMap i.toLinearMap (comul h) := by
  rw [normalEquiv_tmul, Bialgebra.comul_mul, comul_coinvariant i π split]
  exact congrArg (_ * ·) (CoalgHomClass.map_comp_comul_apply i h).symm

end CatLib.RadfordBiproduct

