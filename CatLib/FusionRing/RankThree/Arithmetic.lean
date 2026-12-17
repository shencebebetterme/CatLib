/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rank three: the numerical consequences of the twist bounds

Section 2 and the arithmetic parts of Sections 4–5 of Sébastien Palcoux,
*Grothendieck rings of complex fusion categories: rank 3*,
<https://hexagonmath.org/2611.00642v1>. The two-moment inequality is an explicit
hypothesis of the final reduction below.
-/

@[expose] public section

namespace CatLib.RankThree

/-- The four structure constants of the self-dual presentation, with the
associativity constraint from equation (2.2). -/
structure Parameters where
  k : ℕ
  l : ℕ
  m : ℕ
  n : ℕ
  assoc : k ^ 2 + l ^ 2 = k * n + l * m + 1
  deriving DecidableEq

/-- Swapping the two nontrivial labels exchanges k and l, and m and n. -/
def Parameters.swap (p : Parameters) : Parameters :=
  ⟨p.l, p.k, p.n, p.m, by linarith only [p.assoc]⟩

namespace Parameters

variable (p : Parameters)

/-- The trace of the Casimir multiplication matrix, in its symmetric form. -/
def b : ℤ := 7 + 3 * (p.k : ℤ)^2 + 3 * (p.l : ℤ)^2 + (p.m : ℤ)^2 + (p.n : ℤ)^2

/-- The codegree determinant in its sum-of-squares form. -/
def c : ℤ := 4 * p.b - 9 + ((p.k : ℤ) * p.l - (p.m : ℤ) * p.n)^2 +
  (2 * ((p.k : ℤ)^2 - (p.l : ℤ) * p.m) - 1)^2

theorem b_eq : p.b = 9 + ((p.l : ℤ) + p.m)^2 + ((p.k : ℤ) + p.n)^2 := by
  have h : (p.k : ℤ)^2 + (p.l : ℤ)^2 = (p.k : ℤ) * p.n + (p.l : ℤ) * p.m + 1 := by
    exact_mod_cast p.assoc
  unfold b
  linarith only [h]

/-- The square of the odd summand in the determinant is at least one. -/
theorem c_lower : 4 * p.b - 8 ≤ p.c := by
  let t : ℤ := (p.k : ℤ)^2 - (p.l : ℤ) * p.m
  have ht : (2*t-1)^2 ≥ 1 := by
    rcases le_or_gt t 0 with h | h
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg (t-1)]
  unfold c
  nlinarith [sq_nonneg ((p.k : ℤ) * p.l - (p.m : ℤ) * p.n)]

/-- Vanishing of the second mixed coefficient gives the near-group presentation. -/
theorem near_group (hl : p.l = 0) : p.k = 1 ∧ p.n = 0 := by
  have h : p.k * p.k = p.k * p.n + 1 := by simpa [hl, pow_two] using p.assoc
  have hd : p.k ∣ 1 := by
    exact (Nat.dvd_add_iff_right (dvd_mul_right p.k p.n)).mpr (h ▸ dvd_mul_right p.k p.k)
  have hk := Nat.dvd_one.mp hd
  simp_all

/-- Numerical consequence of the cubic bound in Proposition 4.1 when both
mixed coefficients are positive. The two outputs differ by exchanging X and Y. -/
theorem cubic_parameters (hk : 0 < p.k) (hl : 0 < p.l) (hc : 2*p.c ≤ 7*p.b) :
    p.k = 1 ∧ p.l = 1 ∧ p.m + p.n = 1 := by
  have hb : p.b ≤ 16 := by linarith [p.c_lower]
  unfold b at hb
  have force (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
      (hs : 3 * (a : ℤ)^2 + 3 * (d : ℤ)^2 ≤ 9) : a = 1 := by
    by_contra h
    have h2 : (2 : ℤ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
    have h1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith [sq_nonneg ((a : ℤ)-2), sq_nonneg ((d : ℤ)-1)]
  have hs : 3*(p.k : ℤ)^2 + 3*(p.l : ℤ)^2 ≤ 9 := by
    nlinarith [sq_nonneg (p.m : ℤ), sq_nonneg (p.n : ℤ)]
  have K := force _ _ hk hl hs
  have L := force _ _ hl hk (by linarith only [hs])
  have h := p.assoc
  simp [K, L] at h
  exact ⟨K, L, by omega⟩

/-- The real inequality from Proposition 5.1 after substituting
u = 1 − 2b/c and D = 1 + x² + y². -/
def TwoMomentBound (x y : ℝ) : Prop :=
  100 * (1 - 2 * (p.b : ℝ) / (p.c : ℝ)) ≤
    34 + (66 + 18 * (x+y)) / (1+x^2+y^2)

private theorem incompatible_large_dimension {x y : ℝ} (h : p.TwoMomentBound x y)
    (hb : 22 ≤ p.b) (hd : 16 ≤ 1+x^2+y^2) : False := by
  have hb' : (22 : ℝ) ≤ p.b := by exact_mod_cast hb
  have hc' : 4*(p.b : ℝ)-8 ≤ p.c := by exact_mod_cast p.c_lower
  have hc : (0 : ℝ) < p.c := by linarith
  have hu : 9/20 ≤ 1 - 2*(p.b : ℝ)/p.c := by
    apply le_sub_comm.mp
    rw [div_le_iff₀ hc]
    linarith
  have hd' : 0 < 1+x^2+y^2 := by linarith
  have hm : 11 ≤ (66+18*(x+y))/(1+x^2+y^2) := by
    unfold TwoMomentBound at h
    linarith
  rw [le_div_iff₀ hd'] at hm
  nlinarith [sq_nonneg (x-2), sq_nonneg (y-2)]

/-- With both mixed coefficients positive, the two-moment test forces
k = l = 1, with m+n = 1. Only the mixed-product dimension relation is needed. -/
theorem positive_parameters {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hk : 0 < p.k) (hl : 0 < p.l) (hm : p.TwoMomentBound x y)
    (hxy : x*y = p.k*x + p.l*y) : p.k = 1 ∧ p.l = 1 ∧ p.m+p.n = 1 := by
  by_cases h : p.k = 1 ∧ p.l = 1
  · have ha := p.assoc
    simp [h.1, h.2] at ha
    exact ⟨h.1, h.2, by omega⟩
  exfalso
  have hs : 3 ≤ p.k + p.l := by omega
  have hk' : 1 ≤ (p.k : ℝ) := by exact_mod_cast hk
  have hl' : 1 ≤ (p.l : ℝ) := by exact_mod_cast hl
  have hs' : (3 : ℝ) ≤ p.k + p.l := by exact_mod_cast hs
  have hkl : 2 ≤ (p.k : ℝ)*p.l := by nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hl')]
  have hxl : 0 < x - p.l := by
    apply pos_of_mul_pos_left (b := y) _ hy.le
    nlinarith [mul_pos (lt_of_lt_of_le zero_lt_one hk') hx]
  have hyk : 0 < y - p.k := by
    apply pos_of_mul_pos_left (b := x) _ hx.le
    nlinarith [mul_pos (lt_of_lt_of_le zero_lt_one hl') hy]
  have H : 11/2 < x+y := by
    by_contra! H
    have low : 0 ≤ (x - p.l) + (y - p.k) := by linarith
    have high : (x-p.l)+(y-p.k) ≤ 5/2 := by linarith
    nlinarith [sq_nonneg ((x-p.l)-(y-p.k)),
      mul_nonneg (sub_nonneg.mpr high) (by linarith : 0 ≤ 5/2 + ((x-p.l)+(y-p.k)))]
  have hd : 16 ≤ 1+x^2+y^2 := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (x+y-11/2)]
  apply p.incompatible_large_dimension hm _ hd
  have hkz : (1 : ℤ) ≤ p.k := by exact_mod_cast hk
  have hlz : (1 : ℤ) ≤ p.l := by exact_mod_cast hl
  have hz : (3 : ℤ) ≤ p.k + p.l := by exact_mod_cast hs
  unfold b
  rcases le_or_gt (p.k : ℤ) 1 with h | h
  · nlinarith [sq_nonneg ((p.k : ℤ)-1), sq_nonneg ((p.l : ℤ)-2),
      sq_nonneg (p.m : ℤ), sq_nonneg (p.n : ℤ)]
  · nlinarith [sq_nonneg ((p.k : ℤ)-2), sq_nonneg ((p.l : ℤ)-1),
      sq_nonneg (p.m : ℤ), sq_nonneg (p.n : ℤ)]

/-- The near-group endpoint in Section 5. The contradiction is over ℝ using
rational inequalities, including the strict exclusion at multiplicity three. -/
theorem near_group_multiplicity {x : ℝ} (hl : p.l = 0) (hx : 0 < x)
    (hxx : x^2 = 2 + p.m*x) (hm : p.TwoMomentBound x 1) : p.m ≤ 2 := by
  obtain ⟨hk, hn⟩ := p.near_group hl
  by_contra! he
  have hm3 : (3 : ℝ) ≤ p.m := by exact_mod_cast he
  have hb : (p.b : ℝ) = 10+(p.m : ℝ)^2 := by simp [b, hk, hl, hn]
  have hc : (p.c : ℝ) = 32+4*(p.m : ℝ)^2 := by simp [c, b, hk, hl, hn]; ring
  have hcpos : 0 < 32 + 4*(p.m : ℝ)^2 := by positivity
  have hu : (15/34 : ℝ) ≤ 1 - 2*(p.b : ℝ)/p.c := by
    rw [hb, hc]
    apply le_sub_comm.mp
    rw [div_le_iff₀ hcpos]
    nlinarith [sq_nonneg ((p.m : ℝ)-3)]
  unfold TwoMomentBound at hm
  have H : (172/17 : ℝ) ≤ (84+18*x)/(2+x^2) := by
    have H' : (172/17 : ℝ) ≤ (66+18*(x+1))/(1+x^2+1^2) := by
      linarith only [hu, hm]
    convert H' using 1
    ring
  rw [le_div_iff₀ (by positivity)] at H
  have hquad : 2+3*x ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm3) hx.le]
  have hcap : x ≤ 74/21 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hcap) (by linarith : 0 ≤ 74/21+x-3)]

end Parameters

end CatLib.RankThree
