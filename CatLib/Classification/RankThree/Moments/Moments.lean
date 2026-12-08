module

public import CatLib.FusionRing.RankThree.Arithmetic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Finite twist moments in rank three

The estimates in Sections 3–5 of <https://hexagonmath.org/2611.00642v1>
only use the real parts of the twists. With r = cos θ, the squared
modulus of 3 + 4z + 3z² is (4 + 6r)². The analogous square for
1 + z + ⋯ + z⁶ gives the cubic estimate.
-/

@[expose] public section

namespace CatLib.RankThree

open Finset

variable {ι : Type*} [Fintype ι]

/-- The polynomial giving the real part of the j-th power of a point
on the unit circle from its real part. -/
def cosinePower : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, r => r
  | j+2, r => 2*r*cosinePower (j+1) r - cosinePower j r

/-- On a unit-modulus twist, these polynomials recover ordinary complex
power moments by taking real parts. -/
theorem cosinePower_re (z : ℂ) (hz : Complex.normSq z = 1) (j : ℕ) :
    cosinePower j z.re = (z^j).re := by
  have quad : z^2 + 1 = ((2*z.re : ℝ) : ℂ)*z := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, Complex.normSq_apply] at hz ⊢
      linarith
    · simp [pow_two, Complex.mul_im]
      ring
  induction j using Nat.twoStepInduction with
  | zero => simp [cosinePower]
  | one => simp [cosinePower]
  | more j hj hj' =>
    have recurrence : z^(j+2) + z^j = ((2*z.re : ℝ) : ℂ) * z^(j+1) := by
      linear_combination z^j*quad
    have eqn := congrArg Complex.re recurrence
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at eqn
    rw [cosinePower, hj', hj]
    linarith

/-- Weighted real moment of a finite family of twists. -/
def moment (w r : ι → ℝ) (j : ℕ) : ℝ := ∑ i, w i * cosinePower j (r i)

private theorem forced_mass (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι)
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

/-- Analytic part of Proposition 5.1: a finite positive twist distribution
with the paper's first two moments satisfies the two-moment inequality. -/
theorem twoMomentBound_of_moments (p : Parameters) (x y : ℝ)
    (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (hs : ∀ i ∈ s, r i = 1)
    (hatom : 1 - 2*(p.b : ℝ)/p.c ≤ ∑ i ∈ s, w i)
    (h₀ : moment w r 0 = 1) (h₁ : moment w r 1 = 1/(1+x^2+y^2))
    (h₂ : moment w r 2 ≤ (1+x+y)/(1+x^2+y^2)) : p.TwoMomentBound x y := by
  have eqn : (∑ i, w i * (4+6*r i)^2) =
      34 * moment w r 0 + 48 * moment w r 1 + 18 * moment w r 2 := by
    simp only [moment, cosinePower, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have h := forced_mass w r hw s hs (fun a => 4+6*a)
  rw [eqn, h₀, h₁] at h
  unfold Parameters.TwoMomentBound
  calc
    _ ≤ 34 + 48 * (1/(1+x^2+y^2)) + 18 * ((1+x+y)/(1+x^2+y^2)) := by
      linarith only [h, h₂, hatom]
    _ = _ := by ring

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

/-- Proposition 4.1's numerical conclusion from the mass supplied by central
induction, the signed-codegree comparison, and the six averaged moments. -/
theorem cubic_bound_of_moments (p : Parameters) (b' c' : ℝ)
    (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (hs : ∀ i ∈ s, r i = 1)
    (h₀ : moment w r 0 = 3) (h : ∀ j, 1 ≤ j → j ≤ 6 → moment w r j = 1)
    (hcomp : b'/c' ≤ (p.b : ℝ)/p.c)
    (hatom : (3/2)*((1-2*(p.b : ℝ)/p.c)+(1-2*b'/c')) ≤ ∑ i ∈ s, w i) :
    2*p.c ≤ 7*p.b := by
  have hc : (0 : ℝ) < p.c := by
    have hc := p.c_lower
    unfold Parameters.b at hc
    have hpos : 0 < p.c := by
      nlinarith [sq_nonneg (p.k : ℤ), sq_nonneg (p.l : ℤ), sq_nonneg (p.m : ℤ), sq_nonneg (p.n : ℤ)]
    exact_mod_cast hpos
  simp only [mul_div_assoc] at hatom
  have H : 2/7 ≤ (p.b : ℝ)/p.c := by
    linarith [six_moment_atom_bound w r hw s hs h₀ h]
  rw [le_div_iff₀ hc] at H
  exact_mod_cast (show 2*(p.c : ℝ) ≤ 7*p.b by linarith)

end CatLib.RankThree
