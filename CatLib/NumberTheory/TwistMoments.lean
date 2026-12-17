/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:37:37 +08:00
-/
module

public import CatLib.NumberTheory.TwistPower
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Positive finite twist moments and bounds on prescribed atoms -/

@[expose] public section
namespace CatLib.TwistMoments
open Finset
variable {ι : Type*} [Fintype ι]

/-- Weighted real moment of a finite family of twists. -/
def moment (w r : ι → ℝ) (j : ℕ) : ℝ := ∑ i, w i * cosinePower j (r i)

theorem forced_mass (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι)
    (hs : ∀ i ∈ s, r i = 1) (q : ℝ → ℝ) :
    (q 1)^2 * (∑ i ∈ s, w i) ≤ ∑ i, w i * (q (r i))^2 := by
  calc
    _ = ∑ i ∈ s, w i * (q (r i))^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [hs i hi, mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      mul_nonneg (hw i) (sq_nonneg _))

/-- The degree-two square used in the short-moment obstruction bounds any
specified set of atoms at one, with arbitrary mass and first two moments. -/
theorem two_moment_atom_bound (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι)
    (hs : ∀ i ∈ s, r i = 1) :
    100 * (∑ i ∈ s, w i) ≤ 34*moment w r 0 + 48*moment w r 1 + 18*moment w r 2 := by
  have eqn : (∑ i, w i * (4+6*r i)^2) =
      34 * moment w r 0 + 48 * moment w r 1 + 18 * moment w r 2 := by
    simp only [moment, cosinePower, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have h := forced_mass w r hw s hs (fun a => 4+6*a)
  rw [eqn] at h
  norm_num at h
  exact h

/-- The six real moments of the Galois-averaged squared twists bound their
mass at 1. The polynomial is the centered length-seven geometric sum. -/
theorem six_moment_atom_bound (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι)
    (hs : ∀ i ∈ s, r i = 1) (h₀ : moment w r 0 = 3)
    (h : ∀ j, 1 ≤ j → j ≤ 6 → moment w r j = 1) :
    ∑ i ∈ s, w i ≤ 9/7 := by
  let q := fun a : ℝ => 1 + 2*(cosinePower 1 a + cosinePower 2 a + cosinePower 3 a)
  have eqn : (∑ i, w i*(q (r i))^2) =
      7*moment w r 0 + 12*moment w r 1 + 10*moment w r 2 + 8*moment w r 3 +
      6*moment w r 4 + 4*moment w r 5 + 2*moment w r 6 := by
    simp only [moment, q, cosinePower, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have H := forced_mass w r hw s hs q
  rw [eqn, h₀, h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 3 (by decide) (by decide), h 4 (by decide) (by decide), h 5 (by decide) (by decide),
    h 6 (by decide) (by decide)] at H
  norm_num [q, cosinePower] at H
  linarith

end CatLib.TwistMoments
