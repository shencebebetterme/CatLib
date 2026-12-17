/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:11:52 +08:00
-/
module

public import CatLib.NumberTheory.PowerBounded
public import Mathlib.Analysis.Normed.Field.Ultra

/-! # Absolute values extending finite places

To transfer the ultrametric inequality to an extension, it suffices to
check that natural numbers are in the closed unit ball.
-/

public section
namespace CatLib.Frobenius
open NumberField
open scoped NNReal

/-- A nonnegative-real absolute value is ultrametric if all natural numbers
have absolute value at most one. -/
theorem nonarchimedean_of_natCast_le_one {F : Type*} [Field F]
    (w : AbsoluteValue F ℝ≥0) (h : ∀ n : ℕ, w n ≤ 1) : IsNonarchimedean w := by
  let a : AbsoluteValue F ℝ := {
    toFun x := (w x : ℝ)
    map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
    nonneg' x := (w x).coe_nonneg
    eq_zero' x := by rw [NNReal.coe_eq_zero, w.eq_zero]
    add_le' x y := w.add_le x y }
  let := a.toNormedField
  have : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one h
  intro x y
  exact IsUltrametricDist.norm_add_le_max x y

/-- Every absolute value on the complex numbers extending a finite place
of a number subfield is nonarchimedean. -/
theorem nonarchimedean_of_finitePlace {K : IntermediateField ℚ ℂ} [NumberField K]
    (v : FinitePlace K) (w : AbsoluteValue ℂ ℝ≥0)
    (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a) : IsNonarchimedean w := by
  apply nonarchimedean_of_natCast_le_one
  intro n
  have h := (isIntegral_iff_finitePlace_le_one (n : K)).mp (isIntegral_natCast n) v
  rw [← hw] at h
  simpa using h

end CatLib.Frobenius
