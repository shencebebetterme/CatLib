/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.Fibonacci.Symbols

/-! # Balancing and the Fibonacci S-matrix

The trace of the double braiding is the sum over simple summands of the two
exchange phases times the dimension of the summand. In the order `1, τ`, this
gives the unnormalized S-matrix with rows `(1, φ)` and `(φ, -1)`.
-/

@[expose] public section

noncomputable section

namespace CatLib.Fibonacci

open Label

/-- Dimensions of the simple objects. The dimension of `τ` is the positive golden ratio. -/
def dimension : Label → ℂ
  | vacuum => 1
  | tau => 1 + u

/-- The inverse of the vacuum-to-vacuum F entry gives the simple dimension. -/
theorem dimension_mul_F (a : Label) : dimension a * F a a a a vacuum vacuum = 1 := by
  cases a <;> simp [dimension, F, allowed]
  grind [u_sq]

/-- The twist is the inverse square of the exchange phase on the `τ` channel. -/
def twist : Label → ℂˣ
  | vacuum => 1
  | tau => (Units.mk0 q q_ne_zero)⁻¹ ^ 2

/-- On an admissible fusion channel, the twist of the output equals the product
of the two input twists and the two braiding phases. -/
theorem balancing (a b c : Label) (h : allowed a b c) :
    (twist c : ℂ) = (twist a : ℂ) * (twist b : ℂ) * R a b c * R b a c := by
  cases a <;> cases b <;> cases c <;> simp_all [twist, R, braiding, allowed, q_ne_zero]
  all_goals field_simp [q_ne_zero]

/-- The unnormalized S-matrix, with the vacuum first. -/
def S : Matrix Label Label ℂ
  | vacuum, b => dimension b
  | tau, vacuum => dimension tau
  | tau, tau => -1

/-- The trace of monodromy on simple summands gives the Fibonacci S entries. -/
theorem S_eq_braiding_sum (a b : Label) :
    S a b = ∑ c, R a b c * R b a c * dimension c := by
  rw [sum_labels]
  cases a <;> cases b <;> simp [S, R, braiding, allowed, dimension]
  grind [q_sq, u_sq]

/-- The square of S is the total dimension times the identity matrix. -/
theorem S_squared : S * S = (1 + dimension tau ^ 2) • (1 : Matrix Label Label ℂ) := by
  ext a b
  rw [Matrix.mul_apply, sum_labels]
  cases a <;> cases b <;> simp [S, dimension] <;> ring

/-- The unnormalized S-matrix is nonsingular over the complex numbers. -/
theorem S_det_ne_zero : S.det ≠ 0 := by
  have positive : (1 + dimension tau ^ 2 : ℂ) ≠ 0 := by
    have real_pos : 0 < 1 + (1 + (Real.sqrt 5 - 1) / 2) ^ 2 := by positivity
    change (1 : ℂ) + (1 + (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ)) ^ 2 ≠ 0
    exact_mod_cast real_pos.ne'
  intro h
  have hdet := congrArg Matrix.det S_squared
  exact (pow_ne_zero _ positive) (by simpa [Matrix.det_mul, Matrix.det_smul, h] using hdet.symm)

end CatLib.Fibonacci
