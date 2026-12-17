/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankThree.Arithmetic
public import CatLib.NumberTheory.TwistMoments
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

export CatLib (cosinePower cosinePower_re)

export CatLib.TwistMoments (moment six_moment_atom_bound)

/-- Analytic part of Proposition 5.1: a finite positive twist distribution
with the paper's first two moments satisfies the two-moment inequality. -/
theorem twoMomentBound_of_moments (p : Parameters) (x y : ℝ)
    (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (hs : ∀ i ∈ s, r i = 1)
    (hatom : 1 - 2*(p.b : ℝ)/p.c ≤ ∑ i ∈ s, w i)
    (h₀ : moment w r 0 = 1) (h₁ : moment w r 1 = 1/(1+x^2+y^2))
    (h₂ : moment w r 2 ≤ (1+x+y)/(1+x^2+y^2)) : p.TwoMomentBound x y := by
  have h := TwistMoments.two_moment_atom_bound w r hw s hs
  rw [h₀, h₁] at h
  unfold Parameters.TwoMomentBound
  calc
    _ ≤ 34 + 48 * (1/(1+x^2+y^2)) + 18 * ((1+x+y)/(1+x^2+y^2)) := by
      linarith only [h, h₂, hatom]
    _ = _ := by ring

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
