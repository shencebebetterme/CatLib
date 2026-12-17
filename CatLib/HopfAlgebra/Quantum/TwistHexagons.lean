/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:39:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistLegIdentities

/-! # Twisting both hexagons of a universal R-matrix -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLeg
open TensorProduct
variable {k H : Type*} [Field k] [Ring H] [Algebra k H]
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)

/-- Apply a leg map to an invertible tensor. -/
abbrev onUnits {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) := Units.map f.toMonoidHom

local notation "u₁₂" => onUnits (firstTwo (k := k) (H := H))
local notation "u₁₃" => onUnits (outerTwo (k := k) (H := H))
local notation "u₂₃" => onUnits (lastTwo (k := k) (H := H))
local notation "s₁₂" => onUnits (AlgEquiv.toAlgHom (swapFirst (k := k) (H := H)))
local notation "s₂₃" => onUnits (AlgEquiv.toAlgHom (swapLast (k := k) (H := H)))

private theorem permFirst_firstTwo (z : T₂ˣ) : s₁₂ (u₁₂ z) = u₁₂ (flipUnit z) :=
  Units.ext (swapFirst_firstTwo z.val)

private theorem permLast_lastTwo (z : T₂ˣ) : s₂₃ (u₂₃ z) = u₂₃ (flipUnit z) :=
  Units.ext (swapLast_lastTwo z.val)

private theorem permFirst_lastTwo (z : T₂ˣ) : s₁₂ (u₂₃ z) = u₁₃ z :=
  Units.ext (swapFirst_lastTwo z.val)

private theorem permLast_firstTwo (z : T₂ˣ) : s₂₃ (u₁₂ z) = u₁₃ z :=
  Units.ext (swapLast_firstTwo z.val)

private theorem permFirst_outerTwo (z : T₂ˣ) : s₁₂ (u₁₃ z) = u₂₃ z :=
  Units.ext (swapFirst_outerTwo z.val)

private theorem permLast_outerTwo (z : T₂ˣ) : s₂₃ (u₁₃ z) = u₁₂ z :=
  Units.ext (swapLast_outerTwo z.val)

variable (δ : H →ₐ[k] (H ⊗[k] H))
local notation "d₁" => onUnits (deltaFirst δ)
local notation "d₂" => onUnits (deltaLast δ)

private theorem rotate_left (z : T₂ˣ) : s₂₃ (s₁₂ (d₂ z)) = d₁ (flipUnit z) :=
  Units.ext (rotateLeft_deltaLast δ z.val)

private theorem rotate_right (z : T₂ˣ) : s₁₂ (s₂₃ (d₁ z)) = d₂ (flipUnit z) :=
  Units.ext (rotateRight_deltaFirst δ z.val)

variable (J R : (H ⊗[k] H)ˣ)

private theorem first_cross (hr : ∀ x : H, R.val * δ x = Algebra.TensorProduct.comm k H H (δ x) * R.val) :
    u₁₂ R * d₁ J = s₁₂ (d₁ J) * u₁₂ R :=
  Units.ext (firstTwo_deltaFirst δ R.val hr J.val)

private theorem last_cross (hr : ∀ x : H, R.val * δ x = Algebra.TensorProduct.comm k H H (δ x) * R.val) :
    u₂₃ R * d₂ J = s₂₃ (d₂ J) * u₂₃ R :=
  Units.ext (lastTwo_deltaLast δ R.val hr J.val)

/-- First twisted hexagon. Apply the same cocycle in the orders 123, 312 and 132. -/
theorem twistR_first (hJ : d₁ J * u₁₂ J = d₂ J * u₂₃ J)
    (hR : d₁ R = u₁₃ R * u₂₃ R)
    (hr : ∀ x : H, R.val * δ x = Algebra.TensorProduct.comm k H H (δ x) * R.val) :
    onUnits (deltaFirst (conjugateDelta δ J)) (twistR J R) =
      u₁₃ (twistR J R) * u₂₃ (twistR J R) := by
  have pre := congrArg (fun v => s₂₃ (s₁₂ v)) hJ.symm
  simp only [map_mul, permFirst_firstTwo, permFirst_lastTwo, permLast_firstTwo,
    permLast_outerTwo, rotate_left] at pre
  have mid := congrArg (fun v => s₂₃ v) hJ.symm
  simp only [map_mul, permLast_firstTwo, permLast_lastTwo] at mid
  have cross := congrArg (fun v => s₂₃ v) (first_cross δ J R hr)
  simp only [map_mul, permLast_firstTwo] at cross
  have e : onUnits (deltaFirst (conjugateDelta δ J)) (twistR J R) =
      (u₁₂ J)⁻¹ * d₁ (twistR J R) * u₁₂ J := Units.ext (deltaFirst_conjugate δ J _)
  rw [e]
  simp only [twistR, map_mul, map_inv, hR]
  exact hexagon_cancel _ _ _ _ _ _ _ _ _ _ _ _ _ pre hJ (last_cross δ J R hr) mid cross

/-- Second twisted hexagon. Here the two additional cocycle orders are 231 and 213. -/
theorem twistR_last (hJ : d₁ J * u₁₂ J = d₂ J * u₂₃ J)
    (hR : d₂ R = u₁₃ R * u₁₂ R)
    (hr : ∀ x : H, R.val * δ x = Algebra.TensorProduct.comm k H H (δ x) * R.val) :
    onUnits (deltaLast (conjugateDelta δ J)) (twistR J R) =
      u₁₃ (twistR J R) * u₁₂ (twistR J R) := by
  have pre := congrArg (fun v => s₁₂ (s₂₃ v)) hJ
  simp only [map_mul, permLast_firstTwo, permLast_lastTwo, permFirst_lastTwo,
    permFirst_outerTwo, rotate_right] at pre
  have mid := congrArg (fun v => s₁₂ v) hJ
  simp only [map_mul, permFirst_firstTwo, permFirst_lastTwo] at mid
  have cross := congrArg (fun v => s₁₂ v) (last_cross δ J R hr)
  simp only [map_mul, permFirst_lastTwo] at cross
  have e : onUnits (deltaLast (conjugateDelta δ J)) (twistR J R) =
      (u₂₃ J)⁻¹ * d₂ (twistR J R) * u₂₃ J := Units.ext (deltaLast_conjugate δ J _)
  rw [e]
  simp only [twistR, map_mul, map_inv, hR]
  exact hexagon_cancel _ _ _ _ _ _ _ _ _ _ _ _ _ pre hJ.symm (first_cross δ J R hr) mid cross

end CatLib.TensorLeg
