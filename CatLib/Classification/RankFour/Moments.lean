/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The two quartics in the rank-four sphericality obstruction

This is the final arithmetic step in Palcoux, *Grothendieck rings of complex fusion
categories: rank 4* (hexagon:2611.00645v1), following the finite reduction.
-/

@[expose] public section

namespace CatLib.RankFour

/-- The order-four Fejér kernel, written in the cosine coordinate. Its value at
`x = 1` is four, and its nonnegativity for `x ≥ -1` is visible in factored form. -/
private def fejer (x : ℝ) : ℝ := 2*x^2*(1+x)

/-- Squared-moment estimate used in the quartic branch. Here `w` consists of
the atom weights of the squared-twist measure, `x` is the real part of the twist,
and the three moment hypotheses express the averages of `cos θ, cos 2θ, cos 3θ`.
The rank-four central induction calculation supplies the lower bound on the atom at one. -/
theorem squared_moments_bound {ι : Type*} [Fintype ι] (w x : ι → ℝ) (u v : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, -1 ≤ x i)
    (mass : ∑ i, w i = 4)
    (first : ∑ i, w i * x i = 1)
    (second : ∑ i, w i * (2*x i^2-1) = 1)
    (third : ∑ i, w i * (4*x i^3-3*x i) = 1)
    (atom : 2*(u+v) ≤ ∑ i, if x i = 1 then w i else 0) : u+v ≤ 7/8 := by
  have hle : (∑ i, 4 * (if x i = 1 then w i else 0)) ≤ ∑ i, w i * fejer (x i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : x i = 1
    · norm_num [hi, fejer, mul_comm]
    · simp only [ite_eq_right hi, mul_zero]
      exact mul_nonneg (hw i) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (by linarith [hx i]))
  have value : ∑ i, w i * fejer (x i) = 7 := by
    calc
      _ = ∑ i, (w i + (3/2)*(w i*x i) + w i*(2*x i^2-1) +
                (1/2)*(w i*(4*x i^3-3*x i))) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold fejer
        ring
      _ = 7 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mass, first, second, third]
        norm_num
  rw [← Finset.mul_sum, value] at hle
  linarith

/-- Coefficients in descending order after the leading coefficient of a monic quartic. -/
structure Quartic where
  cubic : ℝ
  quadratic : ℝ
  linear : ℝ
  constant : ℝ

/-- The coefficients of `(X-a)(X-b)(X-c)(X-d)`, including repeated roots. -/
def Quartic.fromRoots (r : Fin 4 → ℝ) : Quartic :=
  let a := r 0
  let b := r 1
  let c := r 2
  let d := r 3
  ⟨-(a+b+c+d), a*b+a*c+a*d+b*c+b*d+c*d, -(a*b*c+a*b*d+a*c*d+b*c*d), a*b*c*d⟩

/-- Expansion of `(X² + aX + b)(X² + cX + d)`. -/
def Quartic.fromQuadratics (a b c d : ℝ) : Quartic :=
  ⟨a+c, b+a*c+d, a*d+b*c, b*d⟩

/-- The second power sum of the reciprocal roots, expressed in the coefficients. -/
noncomputable def Quartic.reciprocalMoment (p : Quartic) : ℝ :=
  (p.linear / p.constant)^2 - 2 * p.quadratic / p.constant

/-- Vieta's identities recover the sum of the inverse squares from three coefficients. -/
theorem Quartic.reciprocalMoment_fromRoots (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0) :
    (Quartic.fromRoots r).reciprocalMoment = ∑ i, (r i)⁻¹ ^ 2 := by
  simp only [reciprocalMoment, fromRoots, Fin.sum_univ_four]
  field_simp [hr]
  ring

/-- The ordinary polynomial of the last candidate in the finite reduction. -/
def ordinaryCasimir : Quartic := ⟨-288, 2880, -9216, 9216⟩

/-- The first signed polynomial from the same reduction. -/
def firstSignedCasimir : Quartic := ⟨-96, 1728, -9216, 9216⟩

/-- The second signed polynomial, in the factorized form given in the paper. -/
def secondSignedCasimir : Quartic := Quartic.fromQuadratics (-72) 96 (-24) 96

theorem ordinary_reciprocalMoment : ordinaryCasimir.reciprocalMoment = 3/8 := by
  norm_num [ordinaryCasimir, Quartic.reciprocalMoment]

theorem firstSigned_reciprocalMoment : firstSignedCasimir.reciprocalMoment = 5/8 := by
  norm_num [firstSignedCasimir, Quartic.reciprocalMoment]

theorem secondSigned_reciprocalMoment : secondSignedCasimir.reciprocalMoment = 7/12 := by
  norm_num [secondSignedCasimir, Quartic.fromQuadratics, Quartic.reciprocalMoment]

/-- Both signed candidates violate the squared-moment bound `u + v ≤ 7/8`. -/
theorem last_candidates_excluded (f g : Fin 4 → ℝ) (hf : ∀ i, f i ≠ 0)
    (hg : ∀ i, g i ≠ 0) (hR : Quartic.fromRoots f = ordinaryCasimir)
    (hT : Quartic.fromRoots g = firstSignedCasimir ∨ Quartic.fromRoots g = secondSignedCasimir) :
    7/8 < (∑ i, (f i)⁻¹ ^ 2) + ∑ i, (g i)⁻¹ ^ 2 := by
  rw [← Quartic.reciprocalMoment_fromRoots f hf, ← Quartic.reciprocalMoment_fromRoots g hg,
    hR, ordinary_reciprocalMoment]
  rcases hT with h | h
  · rw [h, firstSigned_reciprocalMoment]
    norm_num
  · rw [h, secondSigned_reciprocalMoment]
    norm_num

end CatLib.RankFour
