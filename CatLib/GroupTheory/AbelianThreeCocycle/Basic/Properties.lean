/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.AbelianCocycle.Basic.
-/
module
public import CatLib.GroupTheory.AbelianThreeCocycle.Basic

@[expose] public section
/-! # Identities for abelian 3-cocycles -/

namespace groupCohomology

variable {G A : Type*} [CommGroup G] [CommGroup A]

namespace IsAbelianMulCocycle₃

variable {ω : G → G → G → A} {c : G → G → A}

/-- The double braiding scalar `c(g,h) c(h,g)` is multiplicative in the first variable. -/
theorem pairing_mul_left (h : IsAbelianMulCocycle₃ ω c) (a b d : G) :
    c (a * b) d * c d (a * b) = (c a d * c d a) * (c b d * c d b) := by
  apply Additive.ofMul.injective
  have h₁ := congrArg Additive.ofMul (h.2.2 a b d)
  have h₂ := congrArg Additive.ofMul (h.2.1 d a b)
  simp only [ofMul_mul, ofMul_inv] at h₁ h₂ ⊢
  linear_combination (norm := abel) h₁ + h₂

/-- The double braiding scalar `c(g,h) c(h,g)` is multiplicative in the second variable. -/
theorem pairing_mul_right (h : IsAbelianMulCocycle₃ ω c) (a b d : G) :
    c a (b * d) * c (b * d) a = (c a b * c b a) * (c a d * c d a) := by
  rw [mul_comm (c a (b * d)), h.pairing_mul_left, mul_comm (c b a), mul_comm (c d a)]

/-- The double braiding scalar with the identity in the first place is trivial. -/
theorem pairing_one_left (h : IsAbelianMulCocycle₃ ω c) (a : G) : c 1 a * c a 1 = 1 := by
  have h₁ := h.pairing_mul_left 1 1 a
  rw [mul_one] at h₁
  exact mul_eq_left.mp h₁.symm

/-- The double braiding scalar with the identity in the second place is trivial. -/
theorem pairing_one_right (h : IsAbelianMulCocycle₃ ω c) (a : G) : c a 1 * c 1 a = 1 := by
  rw [mul_comm, h.pairing_one_left]

/-- The twist scalar `q(g) = c(g,g)` is a quadratic function:
`q(gh) = c(g,h) c(h,g) q(g) q(h)`. -/
theorem quad_mul (h : IsAbelianMulCocycle₃ ω c) (a b : G) :
    c (a * b) (a * b) = c a b * c b a * c a a * c b b := by
  apply Additive.ofMul.injective
  have h₁ := congrArg Additive.ofMul (h.2.2 a b (a * b))
  have h₂ := congrArg Additive.ofMul (h.2.1 a a b)
  have h₃ := congrArg Additive.ofMul (h.2.1 b a b)
  have h₄ := h.1 a b a b
  rw [mul_comm b a] at h₄
  have h₄ := congrArg Additive.ofMul h₄
  simp only [ofMul_mul, ofMul_inv] at h₁ h₂ h₃ h₄ ⊢
  linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄

/-- The twist scalar of the identity is trivial. -/
theorem quad_one (h : IsAbelianMulCocycle₃ ω c) : c 1 1 = 1 := by
  have h₁ := h.quad_mul 1 1
  rw [mul_one] at h₁
  have h₂ := h.pairing_one_left 1
  rw [h₂, one_mul] at h₁
  exact mul_eq_left.mp h₁.symm

/-- The twist scalar takes the same value on an element and on its inverse. -/
theorem quad_inv (h : IsAbelianMulCocycle₃ ω c) (a : G) : c a⁻¹ a⁻¹ = c a a := by
  have h₁ := h.quad_mul a a⁻¹
  have h₂ := h.pairing_mul_right a a a⁻¹
  rw [mul_inv_cancel, h.quad_one] at h₁
  rw [mul_inv_cancel, h.pairing_one_right] at h₂
  apply Additive.ofMul.injective
  have h₁ := congrArg Additive.ofMul h₁
  have h₂ := congrArg Additive.ofMul h₂
  simp only [ofMul_mul, ofMul_one] at h₁ h₂ ⊢
  linear_combination (norm := abel) h₂ - h₁

end IsAbelianMulCocycle₃

end groupCohomology
