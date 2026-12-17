/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchResult
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # The field degree of the last ordinary Casimir

A proper monic divisor of the last quartic has degree one or two after
exchanging the factors. Its values at 2 and 3 divide 16 and −207. Two values
determine a monic quadratic, so divisibility at further integers finishes
the irreducibility test over the integers.
-/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour Polynomial
open scoped Polynomial

private def value (x : ℤ) : ℤ := x^4-288*x^3+2880*x^2-9216*x+9216

private def interpolate (a b c x : ℤ) : ℤ :=
  a + (b-a)*(x-2) + c*(x-2)*(x-3)

private theorem evaluations :
    ∀ a ∈ Finset.Icc (-16 : ℤ) 16, a ∣ 16 →
    ∀ b ∈ Finset.Icc (-207 : ℤ) 207, b ∣ -207 →
    ∀ c ∈ ([0,1] : List ℤ), (c=0 → b=a+1) →
    ¬ ∀ k ∈ ([-3,0,1,4] : List ℤ), interpolate a b c k ∣ value k := by
  decide +kernel

private theorem bounds_of_dvd {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) :
    x ∈ Finset.Icc (-|y|) |y| := by
  have hn := Int.natAbs_le_of_dvd_ne_zero h hy
  have ha : |x| ≤ |y| := by simpa only [Int.abs_eq_natAbs, Int.ofNat_le] using hn
  exact Finset.mem_Icc.mpr (abs_le.mp ha)

private theorem interpolate_eval (q : ℤ[X]) (hq : q.natDegree ≤ 2) (x : ℤ) :
    q.eval x = interpolate (q.eval 2) (q.eval 3) (q.coeff 2) x := by
  have exp (y : ℤ) : q.eval y = q.coeff 0 + q.coeff 1*y + q.coeff 2*y^2 := by
    have h := q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
    conv_lhs => rw [h]
    simp [Finset.sum_range_succ]
  rw [exp x,exp 2,exp 3]
  unfold interpolate
  ring

private theorem finalQuartic_monic :
    (Coefficients.polynomial ⟨-288,2880,-9216,9216⟩).Monic := by
  unfold Coefficients.polynomial
  monicity <;> norm_num

private theorem finalQuartic_irreducible :
    Irreducible (Coefficients.polynomial ⟨-288,2880,-9216,9216⟩) := by
  let P := Coefficients.polynomial ⟨-288,2880,-9216,9216⟩
  have deg : P.natDegree = 4 := by dsimp [P,Coefficients.polynomial]; compute_degree <;> norm_num
  have p1 : P ≠ 1 := fun h => by simp [h] at deg
  apply (finalQuartic_monic.irreducible_iff_lt_natDegree_lt p1).mpr
  intro q hmon hdeg hdiv
  change q.natDegree ∈ Finset.Ioc 0 (P.natDegree/2) at hdeg
  rw [deg] at hdeg
  have small := Finset.mem_Ioc.mp hdeg
  have hd : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  have evalD (k : ℤ) : q.eval k ∣ value k := by
    have he : q.eval k ∣ P.eval k := eval_dvd hdiv
    simpa [P,Coefficients.polynomial,value,sub_eq_add_neg] using he
  let a := q.eval 2
  let b := q.eval 3
  have ha : a ∣ 16 := evalD 2
  have hb : b ∣ -207 := evalD 3
  have hA : a ∈ Finset.Icc (-16 : ℤ) 16 := by simpa using bounds_of_dvd ha (by decide)
  have hB : b ∈ Finset.Icc (-207 : ℤ) 207 := by simpa using bounds_of_dvd hb (by decide)
  have hc : q.coeff 2 ∈ ([0,1] : List ℤ) := by
    rcases hd with h | h
    · simp [coeff_eq_zero_of_natDegree_lt (show q.natDegree < 2 by omega)]
    · simp [← h,hmon.coeff_natDegree]
  have inc (h : q.coeff 2 = 0) : b=a+1 := by
    rcases hd with h₁ | h₂
    · dsimp [a,b]
      rw [hmon.eq_X_add_C h₁]
      simp
      ring
    · have := hmon.coeff_natDegree
      rw [h₂,h] at this
      contradiction
  apply evaluations a hA ha b hB hb _ hc inc
  intro k _
  rw [← interpolate_eval q (by omega)]
  exact evalD k

/-- The Casimir polynomial of the sole ordinary survivor is irreducible over ℚ. -/
theorem finalOrdinary_irreducible :
    Irreducible (finalOrdinary.casimir.charpoly.map (algebraMap ℤ ℚ)) := by
  have h := (finalQuartic_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    finalQuartic_irreducible
  rwa [← finalOrdinary_coefficients,coefficients_polynomial] at h

end Papers.Rank4
