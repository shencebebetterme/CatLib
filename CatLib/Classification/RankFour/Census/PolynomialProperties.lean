/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.Polynomial
public import CatLib.Classification.RankFour.Moments
import Mathlib.Tactic.ComputeDegree

/-! # Reading a monic quartic back from its polynomial

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §12 (v1).
-/

@[expose] public section
namespace CatLib.RankFour.Census

theorem Coefficients.monic (q : Coefficients) : q.polynomial.Monic := by
  unfold Coefficients.polynomial
  monicity <;> norm_num

theorem Coefficients.natDegree (q : Coefficients) : q.polynomial.natDegree = 4 := by
  unfold Coefficients.polynomial
  compute_degree <;> norm_num

@[simp] theorem Coefficients.coeff_zero (q : Coefficients) : q.polynomial.coeff 0 = q.constant := by
  simp [Coefficients.polynomial]

theorem Coefficients.polynomial_injective : Function.Injective Coefficients.polynomial := by
  intro p q h
  have hc (i : ℕ) := congrArg (fun f : Polynomial ℤ => f.coeff i) h
  have hc3 := hc 3
  have hc2 := hc 2
  have hc1 := hc 1
  have hc0 := hc 0
  cases p
  cases q
  norm_num only [Coefficients.polynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    reduceCtorEq, Nat.reduceEqDiff, ite_true, ite_false, add_zero, zero_add] at hc3 hc2 hc1 hc0
  congr

/-- Extend the coefficients to the reals to compare the moment formulas. -/
def Coefficients.realQuartic (q : Coefficients) : Quartic :=
  ⟨q.cubic,q.quadratic,q.linear,q.constant⟩

end CatLib.RankFour.Census
