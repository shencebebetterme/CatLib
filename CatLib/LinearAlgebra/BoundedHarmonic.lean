/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:32:29 +08:00
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic

/-! # Bounded harmonic functions for two commuting steps

If a bounded real function is unchanged by averaging two steps with fixed
positive probabilities, and the steps commute on its values, each step
preserves the function. The proof sums the one-step conditional variance.
-/

public section
namespace CatLib

/-- A bounded harmonic function is invariant under each of two commuting steps.
Commutation is needed only after evaluating the function. -/
theorem eq_of_bounded_harmonic {A : Type*} (j g : A → A) (h : A → ℝ) {p q M : ℝ}
    (hp : 0 < p) (hq : 0 < q) (total : p + q = 1) (bound : ∀ x, |h x| ≤ M)
    (harm : ∀ x, p * h (j x) + q * h (g x) = h x)
    (comm : ∀ x, h (j (g x)) = h (g (j x))) (x : A) :
    h (j x) = h x ∧ h (g x) = h x := by
  let P (v : A → ℝ) (y : A) := p * v (j y) + q * v (g y)
  let d (y : A) := h (j y) - h (g y)
  have harmonic (y : A) : P d y = d y := by
    dsimp [P, d]
    rw [← comm, mul_sub, mul_sub]
    have a := harm (j y)
    rw [← comm] at a
    linarith only [a, harm (g y)]
  have var (a b : ℝ) : p * a ^ 2 + q * b ^ 2 =
      (p * a + q * b) ^ 2 + p * q * (a - b) ^ 2 := by
    rw [show q = 1 - p by linarith]
    ring
  have dh (y : A) : d y ^ 2 ≤ P (fun z => d z ^ 2) y := by
    change _ ≤ p * _ + q * _
    rw [var, ← show P d y = p * d (j y) + q * d (g y) from rfl, harmonic]
    exact le_add_of_nonneg_right (by positivity)
  have varh (y : A) : P (fun z => h z ^ 2) y = h y ^ 2 + p * q * d y ^ 2 := by
    exact (var _ _).trans (by rw [harm])
  have bounded (n : ℕ) (y : A) : h y ^ 2 + (n : ℝ) * (p*q) * d y ^ 2 ≤ M ^ 2 := by
    induction n generalizing y with
    | zero =>
      simpa using (sq_le_sq₀ (abs_nonneg (h y)) ((abs_nonneg _).trans (bound y))).mpr (bound y)
    | succ n ih =>
      have t := add_le_add (mul_le_mul_of_nonneg_left (ih (j y)) hp.le)
        (mul_le_mul_of_nonneg_left (ih (g y)) hq.le)
      have dd := mul_le_mul_of_nonneg_left (dh y) (show 0 ≤ (n : ℝ) * (p*q) by positivity)
      have hh := varh y
      dsimp only [P] at hh dd
      rw [Nat.cast_succ]
      nlinarith only [hh, dd, t, congrArg (· * M ^ 2) total]
  have dz : d x = 0 := by
    by_contra hn
    have pos : 0 < p * q * d x ^ 2 := mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero hn)
    obtain ⟨n, hn⟩ := exists_nat_gt (M ^ 2 / (p*q*d x ^ 2))
    have t := (div_lt_iff₀ pos).mp hn
    nlinarith [bounded n x, sq_nonneg (h x)]
  have e : h (j x) = h (g x) := sub_eq_zero.mp dz
  have u := harm x
  rw [e, ← add_mul, total, one_mul] at u
  exact ⟨e.trans u, u⟩

/-- An additive weight bounded by a positive size scales on each commuting
summand as soon as it scales on their sum. -/
theorem weight_of_commuting_summands {A : Type*} (j g : A → A) (w d : A → ℝ) {a b M : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hn : ∀ x, 0 ≤ w x) (dn : ∀ x, 0 ≤ d x)
    (bound : ∀ x, w x ≤ M * d x) (dj : ∀ x, d (j x) = a * d x)
    (dg : ∀ x, d (g x) = b * d x) (split : ∀ x, w (j x) + w (g x) = (a+b) * w x)
    (comm : ∀ x, w (j (g x)) = w (g (j x))) (x : A) : w (j x) = a * w x := by
  have hz (y : A) (h : d y = 0) : w y = 0 := le_antisymm (by simpa [h] using bound y) (hn y)
  rcases hb.eq_or_lt with rfl | hb
  · have z := hz (g x) (by rw [dg, zero_mul])
    simpa [z] using split x
  by_cases dx : d x = 0
  · rw [hz x dx, hz (j x) (by rw [dj, dx, mul_zero]), mul_zero]
  let P := { y : A // 0 < d y }
  let J (y : P) : P := ⟨j y, by rw [dj]; exact mul_pos ha y.2⟩
  let G (y : P) : P := ⟨g y, by rw [dg]; exact mul_pos hb y.2⟩
  let h (y : P) := w y / d y
  have ab := add_pos ha hb
  have harm (y : P) : a / (a+b) * h (J y) + b / (a+b) * h (G y) = h y := by
    change _ * (w (j y) / d (j y)) + _ * (w (g y) / d (g y)) = w y / d y
    rw [dj, dg]
    field_simp [ha.ne', hb.ne', ab.ne', y.2.ne']
    nlinarith only [split y]
  have cm (y : P) : h (J (G y)) = h (G (J y)) := by
    change w (j (g y)) / d (j (g y)) = w (g (j y)) / d (g (j y))
    rw [comm, dj, dg, dg, dj, mul_left_comm]
  have bh (y : P) : |h y| ≤ M := by
    rw [abs_of_nonneg (div_nonneg (hn y) y.2.le)]
    exact (div_le_iff₀ y.2).mpr (bound y)
  let X : P := ⟨x,lt_of_le_of_ne (dn x) (Ne.symm dx)⟩
  have eq := (eq_of_bounded_harmonic J G h (div_pos ha ab) (div_pos hb ab)
    (by rw [← add_div, div_self ab.ne']) bh harm cm X).1
  change w (j x) / d (j x) = w x / d x at eq
  rw [dj, div_mul_eq_div_div, div_left_inj' dx, div_eq_iff ha.ne'] at eq
  simpa [mul_comm] using eq

end CatLib
