/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 11:09:34 +08:00
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Rank-two dimension vectors over the golden ratio

For a symmetric integral matrix with Perron root `φ` or `1 + 3φ`, the smaller
coordinate of a positive eigenvector determines the other. Conversely a
sharp norm identity and integrality can force a dimension vector to have
only two entries.
-/

@[expose] public section
namespace CatLib.GoldenRatio
open scoped goldenRatio
open Finset

/-- Uniqueness of the integral coordinates in the basis `1, φ`. -/
theorem coeff {a b c d : ℤ} (h : (a : ℝ) + b * φ = c + d * φ) :
    a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hn
    apply (irrational_iff_ne_rational _).mp Real.goldenRatio_irrational (c - a) (b - d)
      (sub_ne_zero.mpr hn)
    apply (eq_div_iff (by exact_mod_cast sub_ne_zero.mpr hn : ((b - d : ℤ) : ℝ) ≠ 0)).mpr
    push_cast
    linarith
  subst d
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

theorem coeff_nat {a b c d : ℕ} (h : (a : ℝ) + b * φ = c + d * φ) :
    a = c ∧ b = d := by
  exact_mod_cast coeff (a := a) (b := b) (c := c) (d := d) (by push_cast; exact h)

private theorem trace_det {u v : ℝ} (hu : 0 < u) {x y z a b : ℕ}
    (hb : 0 < b)
    (h : x * u + y * v = (a + b * φ) * u)
    (g : y * u + z * v = (a + b * φ) * v) :
    x + z = 2*a + b ∧ x*z + b^2 = y^2 + a^2 + a*b := by
  have e : ((x : ℝ) + z) * (a + b * φ) + y^2 =
      ((a : ℝ) + b * φ)^2 + x*z := by
    apply mul_right_cancel₀ hu.ne'
    linear_combination (a + b * φ - z) * h + y * g
  have k := coeff_nat (a := (x+z)*a + y^2) (b := (x+z)*b)
    (c := a^2 + b^2 + x*z) (d := (2*a+b)*b) (by
      push_cast
      linear_combination e + (b : ℝ)^2 * Real.goldenRatio_sq)
  have tr := Nat.eq_of_mul_eq_mul_right hb k.2
  have f := k.1
  rw [tr] at f
  refine ⟨tr, ?_⟩
  nlinarith

/-- Order the two weights increasingly. The eigenvalue `φ` or `1 + 3φ`
forces their ratio to be `φ`. -/
theorem weight_ratio {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) {x y z : ℕ}
    {r : ℝ} (hr : r = φ ∨ r = 1 + 3*φ)
    (h : x * u + y * v = r * u) (g : y * u + z * v = r * v) :
    v = φ * u := by
  have hx : (x : ℝ) + y ≤ r := by
    apply le_of_mul_le_mul_right _ hu
    nlinarith
  rcases hr with rfl | rfl
  · have t := trace_det (x := x) (y := y) (z := z) (a := 0) (b := 1) hu
      (by decide) (by simpa) (by simpa)
    have s : x + y < 2 := by exact_mod_cast hx.trans_lt Real.goldenRatio_lt_two
    have : y ≠ 0 := by intro hy; simp [hy] at t
    obtain ⟨rfl,rfl⟩ : x = 0 ∧ y = 1 := by omega
    simpa using h
  · have t := trace_det (x := x) (y := y) (z := z) (a := 1) (b := 3) hu
      (by decide) (by norm_num; exact h) (by norm_num; exact g)
    norm_num at t
    have s : x + y < 6 := by
      have hφ : φ < 5/3 := by nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
      exact_mod_cast (show (x : ℝ) + y < 6 by linarith)
    obtain ⟨rfl,rfl⟩ : x = 1 ∧ y = 3 := by
      have : x ≤ 5 := by omega
      have hz : z = 5 - x := by omega
      rw [hz] at t
      have : y ≤ 5 := by omega
      interval_cases x <;> interval_cases y <;> norm_num at t <;> omega
    norm_num at h
    linarith

/-- An equality case of Cauchy–Schwarz. If every positive entry compatible
with the squared weights is at least `b`, the complement of `m` has size one. -/
theorem card_of_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι) (d : ι → ℝ) (k : ι → ℕ) {b : ℕ} (hb : 0 < b)
    (mass : ∑ i ∈ univ.erase m, d i ^ 2 = (φ * d m)^2)
    (moment : ∑ i ∈ univ.erase m, (k i : ℝ) * d i = b * (φ * d m))
    (norm : ∑ i ∈ univ.erase m, (k i : ℝ)^2 = (b : ℝ)^2)
    (bound : ∀ i, (b : ℝ) * d i = k i * (φ * d m) → b ≤ k i) :
    Fintype.card ι = 2 := by
  let s := univ.erase m
  let w := φ * d m
  have zero : ∑ i ∈ s, ((b : ℝ) * d i - k i * w)^2 = 0 := by
    calc
      _ = ∑ i ∈ s, ((b : ℝ)^2 * d i ^ 2 - 2*b*w * (k i * d i) + w^2 * (k i : ℝ)^2) :=
        sum_congr rfl fun i _ => by ring
      _ = 0 := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
        unfold s w
        rw [mass, moment, norm]
        ring
  have ge (i) (hi : i ∈ s) : b ≤ k i :=
    bound i (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero i hi)))
  have bp : 0 < (b : ℝ)^2 := by positivity
  have le : (s.card : ℝ) * (b : ℝ)^2 ≤ 1 * (b : ℝ)^2 := by
    rw [one_mul, ← nsmul_eq_mul, ← sum_const]
    conv_rhs => rw [← norm]
    exact sum_le_sum fun i hi => by gcongr; exact ge i hi
  have one : s.card ≤ 1 := by exact_mod_cast (le_of_mul_le_mul_right le bp)
  have non : s.Nonempty := by
    by_contra! e
    change ∑ i ∈ s, (k i : ℝ)^2 = _ at norm
    rw [e, sum_empty] at norm
    exact bp.ne norm
  have card : s.card + 1 = Fintype.card ι := card_erase_add_one (mem_univ m)
  have := card_pos.mpr non
  omega

end CatLib.GoldenRatio
