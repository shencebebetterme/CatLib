/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:31:35 +08:00
-/
module

public import CatLib.NumberTheory.OstrikDNumber
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Norm.Basic

/-! # The trace and norm of a d-number in its own number field -/

@[expose] public section
noncomputable section
namespace CatLib
open Polynomial IntermediateField
open scoped IntermediateField

/-- If z is a d-number, its field trace to the power [ℚ(z):ℚ] is an
integer multiple of its field norm. The witness is integral even though
Lean's field trace and norm take values in ℚ. -/
theorem IsDNumber.norm_dvd_trace_pow {z : ℂ} (hz : IsDNumber z) :
    ∃ m : ℤ, Algebra.trace ℚ ℚ⟮z⟯ (AdjoinSimple.gen ℚ z) ^ Module.finrank ℚ ℚ⟮z⟯ =
      Algebra.norm ℚ (AdjoinSimple.gen ℚ z) * (m : ℚ) := by
  let p := minpoly ℤ z
  have integral := hz.choose
  have rat := integral.tower_top (A := ℚ)
  have mapped : minpoly ℚ z = p.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ integral
  have degree : (minpoly ℚ z).natDegree = p.natDegree := by
    rw [mapped, (minpoly.monic integral).natDegree_map]
  have pos : 0 < p.natDegree := minpoly.natDegree_pos integral
  obtain ⟨m,hm⟩ := (isDNumber_iff_minpoly_coeff_dvd integral).mp hz 1 (by decide) pos
  change p.coeff (p.natDegree-1)^p.natDegree = p.coeff 0 ^ 1 * m at hm
  rw [pow_one, ← nextCoeff_of_natDegree_pos pos] at hm
  have trace : Algebra.trace ℚ ℚ⟮z⟯ (AdjoinSimple.gen ℚ z) = -(p.nextCoeff : ℚ) := by
    rw [trace_adjoinSimpleGen rat, mapped, nextCoeff_map (Int.cast_injective (α := ℚ))]
    rfl
  have norm : Algebra.norm ℚ (AdjoinSimple.gen ℚ z) = (-1 : ℚ)^p.natDegree * (p.coeff 0 : ℚ) := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis rat)
    rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim, degree, mapped, coeff_map] at h
    exact h
  refine ⟨m, ?_⟩
  rw [adjoin.finrank rat, degree, trace, norm, ← neg_one_mul (p.nextCoeff : ℚ), mul_pow, mul_assoc]
  exact congrArg ((-1 : ℚ)^p.natDegree * ·) (by exact_mod_cast hm)

/-- An integral quotient E/h bounds the absolute norms of the two minimal
polynomials whenever h is a nonzero d-number. -/
theorem IsDNumber.minpoly_norm_dvd_of_quotient {E h : ℂ} (hh : IsDNumber h)
    (nz : h ≠ 0) (int : IsIntegral ℤ E) (quot : IsIntegral ℤ (E/h)) :
    ((minpoly ℤ h).coeff 0).natAbs ^ (minpoly ℤ E).natDegree ∣
      ((minpoly ℤ E).coeff 0).natAbs ^ (minpoly ℤ h).natDegree := by
  have ih := hh.choose
  have constant : (minpoly ℤ h).coeff 0 ≠ 0 := by
    have v := minpoly.coeff_zero_ne_zero (ih.tower_top (A := ℚ)) nz
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ih,coeff_map] at v
    exact fun a => v (by rw [a,map_zero])
  apply codegree_norm_dvd_of_integral_ratios (minpoly.monic int) (minpoly.monic ih) constant
  intro x hx y hy
  obtain ⟨σ,rfl⟩ := exists_complex_lift_of_minpoly_root int hx
  obtain ⟨τ,rfl⟩ := exists_complex_lift_of_minpoly_root ih hy
  have ratio := ((isDNumber_iff_integral_ratios ih).mp hh (τ.trans σ.symm)).map
    (σ.toAlgHom.restrictScalars ℤ)
  change IsIntegral ℤ (σ (h / σ.symm (τ h))) at ratio
  rw [map_div₀,AlgEquiv.apply_symm_apply] at ratio
  have mixed := (quot.map (σ.toAlgHom.restrictScalars ℤ)).mul ratio
  change IsIntegral ℤ (σ (E/h)*(σ h/τ h)) at mixed
  rwa [map_div₀,div_mul_div_cancel₀ ((map_ne_zero σ).mpr nz)] at mixed

end CatLib
