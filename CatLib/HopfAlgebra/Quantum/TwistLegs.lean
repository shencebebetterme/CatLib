/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:33:08 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistRMatrix

/-! # Permutations of the three legs in a twisted hexagon -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLeg
open TensorProduct

variable {k H : Type*} [Field k] [Ring H] [Algebra k H]
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "α" => Algebra.TensorProduct.assoc k k k H H H

/-- Exchange legs one and two, retaining the right-associated convention. -/
def swapFirst : T₃ ≃ₐ[k] T₃ := Algebra.TensorProduct.leftComm k H H H

/-- Exchange legs two and three. -/
def swapLast : T₃ ≃ₐ[k] T₃ := Algebra.TensorProduct.congr (.refl : H ≃ₐ[k] H) (σ)

theorem assoc_pair_one (z : T₂) : (α) (z ⊗ₜ[k] (1 : H)) = firstTwo z := by
  induction z with
  | tmul a b => rfl
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]

theorem rotateLeft_pair (x : H) (z : T₂) :
    swapLast (swapFirst (x ⊗ₜ[k] z)) = (α) (z ⊗ₜ[k] x) := by
  induction z with
  | tmul a b => rfl
  | add z w hz hw => simp only [tmul_add, add_tmul, map_add, hz, hw]

theorem rotateRight_pair (z : T₂) (x : H) :
    swapFirst (swapLast ((α) (z ⊗ₜ[k] x))) = x ⊗ₜ[k] z := by
  induction z with
  | tmul a b => rfl
  | add z w hz hw => simp only [tmul_add, add_tmul, map_add, hz, hw]

theorem rotateLeft_deltaLast (δ : H →ₐ[k] T₂) (z : T₂) :
    swapLast (swapFirst (deltaLast δ z)) = deltaFirst δ ((σ) z) := by
  induction z with
  | tmul x y => exact rotateLeft_pair x (δ y)
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rotateRight_deltaFirst (δ : H →ₐ[k] T₂) (z : T₂) :
    swapFirst (swapLast (deltaFirst δ z)) = deltaLast δ ((σ) z) := by
  induction z with
  | tmul x y => exact rotateRight_pair (δ x) y
  | add x y hx hy => simp only [map_add, hx, hy]

theorem swapFirst_firstTwo (z : T₂) : swapFirst (firstTwo z) = firstTwo ((σ) z) := by
  induction z with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem swapLast_lastTwo (z : T₂) : swapLast (lastTwo z) = lastTwo ((σ) z) := by
  induction z with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem swapFirst_lastTwo (z : T₂) : swapFirst (lastTwo z) = outerTwo z := by
  induction z with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem swapLast_firstTwo (z : T₂) : swapLast (firstTwo z) = outerTwo z := by
  induction z with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem swapFirst_outerTwo (z : T₂) : swapFirst (outerTwo z) = lastTwo z := by
  induction z with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem swapLast_outerTwo (z : T₂) : swapLast (outerTwo z) = firstTwo z := by
  induction z with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Conjugation in the first tensor leg becomes conjugation by J₁₂. -/
theorem deltaFirst_conjugate (δ : H →ₐ[k] T₂) (J : T₂ˣ) (z : T₂) :
    deltaFirst (conjugateDelta δ J) z =
      firstTwo (J⁻¹).val * deltaFirst δ z * firstTwo J.val := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]
  | tmul a b =>
    change (α) (((J⁻¹).val * δ a * J.val) ⊗ₜ[k] b) =
      firstTwo (J⁻¹).val * (α) (δ a ⊗ₜ[k] b) * firstTwo J.val
    rw [← assoc_pair_one, ← assoc_pair_one, ← map_mul, ← map_mul]
    simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Conjugation in the second tensor leg becomes conjugation by J₂₃. -/
theorem deltaLast_conjugate (δ : H →ₐ[k] T₂) (J : T₂ˣ) (z : T₂) :
    deltaLast (conjugateDelta δ J) z =
      lastTwo (J⁻¹).val * deltaLast δ z * lastTwo J.val := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]
  | tmul a b =>
    change a ⊗ₜ[k] ((J⁻¹).val * δ b * J.val) =
      ((1 : H) ⊗ₜ[k] (J⁻¹).val) * (a ⊗ₜ[k] δ b) * (1 ⊗ₜ[k] J.val)
    simp [Algebra.TensorProduct.tmul_mul_tmul]

end CatLib.TensorLeg
