/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:09:18 +08:00
-/
module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-! # Rational dimensions of quadratic based rings -/

@[expose] public section
namespace CatLib.RankTwo
open Polynomial

/-- The monic polynomial satisfied by the nonunit dimension in the quadratic rule. -/
noncomputable def dimensionPolynomial (R : Type*) [CommRing R] (m : ℤ) : R[X] :=
  X ^ 2 - (1 + C (m : R) * X)

/-- The rank-two dimension equation has leading coefficient one. -/
theorem dimensionPolynomial_monic (R : Type*) [CommRing R] [Nontrivial R] (m : ℤ) :
    (dimensionPolynomial R m).Monic := by
  apply monic_X_pow_sub
  compute_degree
  norm_num

/-- Any root of the dimension equation in a commutative ring is integral over ℤ. -/
theorem isIntegral_of_dimension_equation {S : Type*} [CommRing S] (m : ℤ) (d : S)
    (hd : d ^ 2 = 1 + (m : S) * d) : IsIntegral ℤ d := by
  refine ⟨dimensionPolynomial ℤ m, dimensionPolynomial_monic _ _, ?_⟩
  change aeval d (dimensionPolynomial ℤ m) = 0
  simp only [dimensionPolynomial, map_sub, map_pow, aeval_X, map_add, map_one, map_mul, aeval_C]
  exact sub_eq_zero.mpr hd

/-- A rational root of the rank-two dimension equation forces the pointed coefficient. -/
theorem coefficient_eq_zero_of_rational_dimension (n : ℕ) (q : ℚ)
    (heq : q ^ 2 = 1 + (n : ℚ) * q) : n = 0 := by
  have hint := isIntegral_of_dimension_equation (n : ℤ) q (by simpa using heq)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  change (z : ℚ) = q at hz
  rw [← hz] at heq
  have hz' : z ^ 2 = 1 + (n : ℤ) * z := by exact_mod_cast heq
  have hzunit : IsUnit z := isUnit_of_dvd_one ⟨z - n, by linear_combination -hz'⟩
  rcases Int.isUnit_iff.mp hzunit with rfl | rfl <;> simp_all

end CatLib.RankTwo
