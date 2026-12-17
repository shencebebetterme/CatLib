/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:36:48 +08:00
-/
module

public import CatLib.FusionRing.Sphericalization.FactorSearch
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Data.Nat.Choose.Bounds

/-! # An explicit bound for every monic integer factor

Mignotte's coefficient bound and the coefficient-sum bound for Mahler
measure imply the integer bound 2^degree times the sum of the absolute
coefficients. The same bound applies to the complementary monic factor.
-/

@[expose] public section
namespace CatLib.SignedTensorSearch.MonicData
open Polynomial

def normSum (q : MonicData) : ℕ :=
  ∑ i ∈ Finset.range (q.degree+1), (q.coeff i).natAbs

def factorBound (q : MonicData) : ℕ := 2^q.degree*q.normSum

private theorem complex_norm_int (v : ℤ) : ‖(v:ℂ)‖ = (v.natAbs:ℝ) := by
  simp

private theorem mahler_le_normSum (q : MonicData) :
    (q.polynomial.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ q.normSum := by
  let Q := q.polynomial.map (algebraMap ℤ ℂ)
  have deg : Q.natDegree=q.degree :=
    (natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) _).trans q.natDegree_polynomial
  apply Q.mahlerMeasure_le_sum_norm_coeff.trans_eq
  rw [Polynomial.sum_over_range _ (by simp),deg,normSum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Q]

/-- The search box contains every coefficient of a monic integer divisor,
regardless of the reality or signs of the roots. -/
theorem coefficient_le_factorBound (q : MonicData) {p : ℤ[X]} (mon : p.Monic)
    (div : p ∣ q.polynomial) (i : ℕ) : (p.coeff i).natAbs ≤ q.factorBound := by
  obtain ⟨h,eq⟩ := div
  have hm : h.Monic := mon.of_mul_monic_left (eq ▸ q.monic)
  have deg : p.natDegree ≤ q.degree := by
    rw [← q.natDegree_polynomial,eq,natDegree_mul mon.ne_zero hm.ne_zero]
    omega
  let P := p.map (algebraMap ℤ ℂ)
  let H := h.map (algebraMap ℤ ℂ)
  have hp : 1 ≤ H.mahlerMeasure := one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    (by rw [(hm.map (algebraMap ℤ ℂ)).leadingCoeff,norm_one])
  have bound := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i P H hp
  have factor : P*H=q.polynomial.map (algebraMap ℤ ℂ) := by
    dsimp [P,H]; rw [eq,Polynomial.map_mul]
  rw [factor] at bound
  have degree : P.natDegree=p.natDegree := natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) _
  have c : (P.natDegree.choose i : ℝ) ≤ (2:ℝ)^q.degree := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (degree ▸ deg))
  have endBound := bound.trans (mul_le_mul c (mahler_le_normSum q)
    (Polynomial.mahlerMeasure_nonneg _) (by positivity))
  change ‖(p.map (algebraMap ℤ ℂ)).coeff i‖ ≤ _ at endBound
  rw [coeff_map] at endBound
  change ‖(p.coeff i : ℂ)‖ ≤ _ at endBound
  rw [complex_norm_int] at endBound
  exact_mod_cast endBound

end CatLib.SignedTensorSearch.MonicData
