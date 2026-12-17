/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:16:23 +08:00
-/
module

public import CatLib.NumberTheory.DNumberIdeal
public import CatLib.NumberTheory.DNumberNecessity
public import CatLib.NumberTheory.DNumberSufficiency

/-! # Ostrik's coefficient criterion for d-numbers

Lemma 2.7(i), (ii), (v) of Victor Ostrik, *On formal codegrees of fusion
categories*, [arXiv:0810.3242](https://arxiv.org/abs/0810.3242).
The integral minimal polynomial maps to the rational minimal polynomial.
For a monic polynomial of degree d, the coefficient indexed by i in the
paper is the coefficient of X^(d-i) in Lean.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Polynomial
open scoped Polynomial

/-- The divisibilities of Lemma 2.7(v), in the descending indexing of the paper. -/
def OstrikCoefficientCriterion (p : ℤ[X]) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ p.natDegree → p.coeff 0 ^ i ∣ p.coeff (p.natDegree-i) ^ p.natDegree

/-- An integral quotient of two d-numbers is again a d-number. -/
theorem IsDNumber.div {x y : ℂ} (hx : IsDNumber x) (hy : IsDNumber y)
    (int : IsIntegral ℤ (x/y)) : IsDNumber (x/y) := by
  apply (isDNumber_iff_integral_ratios int).mpr
  intro σ
  have a := (isDNumber_iff_integral_ratios hx.choose).mp hx σ
  have b := ((isDNumber_iff_integral_ratios hy.choose).mp hy σ.symm).map (σ.toAlgHom.restrictScalars ℤ)
  change IsIntegral ℤ (σ (y / σ.symm y)) at b
  rw [map_div₀,AlgEquiv.apply_symm_apply] at b
  rw [map_div₀,div_div_div_comm,div_eq_mul_inv _ (y/σ y),inv_div]
  exact a.mul b

/-- Condition (vi) in Lemma 2.7 suffices for any nonzero root of the
qualifying monic integer polynomial with nonzero constant term. -/
theorem isDNumber_of_monic_polynomial {z : ℂ} {p : ℤ[X]} (mon : p.Monic)
    (deg : 0 < p.natDegree) (nonzero : p.coeff 0 ≠ 0) (root : aeval z p = 0)
    (coeff : OstrikCoefficientCriterion p) : IsDNumber z := by
  apply (isDNumber_iff_integral_ratios ⟨p,mon,root⟩).mpr
  intro σ
  have hσ := aeval_algHom_apply (σ.toAlgHom.restrictScalars ℤ) z p
  have conjugate : aeval (σ z) p = 0 := hσ.trans (by simp [root])
  apply integral_root_ratios_of_coeff_dvd mon deg nonzero _ root conjugate
  intro i hi
  cases i with
  | zero => simp
  | succ i => exact coeff _ (Nat.succ_pos _) hi

/-- Ostrik, Lemma 2.7(i) ⇔ (v). This is an equivalence for every algebraic
integer, including zero and rational integers. -/
theorem isDNumber_iff_minpoly_coeff_dvd {z : ℂ} (int : IsIntegral ℤ z) :
    IsDNumber z ↔ OstrikCoefficientCriterion (minpoly ℤ z) := by
  by_cases zero : z = 0
  · subst z
    have min : minpoly ℤ (0 : ℂ) = X := by
      simpa using (minpoly.eq_X_sub_C_of_algebraMap_inj (0 : ℤ) (Int.cast_injective (α := ℂ)))
    rw [min,isDNumber_iff_integral_ratios int]
    constructor
    · intro _ i lo hi
      rw [natDegree_X] at hi ⊢
      have e : i=1 := by omega
      simp [e]
    · intro _ σ
      simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  let p := minpoly ℤ z
  have constant : p.coeff 0 ≠ 0 := by
    have nz := minpoly.coeff_zero_ne_zero (int.tower_top (A := ℚ)) zero
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int,coeff_map] at nz
    exact fun h => nz (by rw [show (minpoly ℤ z).coeff 0 = 0 from h,map_zero])
  refine ⟨?_,isDNumber_of_monic_polynomial (minpoly.monic int) (minpoly.natDegree_pos int) constant
    (minpoly.aeval ℤ z)⟩
  intro dn i _ hi
  obtain ratios := (isDNumber_iff_integral_ratios int).mp dn
  apply coeff_dvd_of_integral_root_ratios (minpoly.monic int) constant _ i hi
  intro x hx y hy
  obtain ⟨σ,rfl⟩ := exists_complex_lift_of_minpoly_root int hx
  obtain ⟨τ,rfl⟩ := exists_complex_lift_of_minpoly_root int hy
  have h := (ratios (τ.trans σ.symm)).map (σ.toAlgHom.restrictScalars ℤ)
  change IsIntegral ℤ (σ (z / σ.symm (τ z))) at h
  simpa only [map_div₀,AlgEquiv.apply_symm_apply] using h

end CatLib
