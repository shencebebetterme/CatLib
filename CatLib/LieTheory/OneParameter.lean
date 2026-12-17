/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:52:38 +08:00
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Differentiable one-parameter subgroups in normed algebras and circle characters

Kirillov, Examples 3.3, 4.19, and 4.27. -/

@[expose] public section

namespace CatLib.LieTheory

open NormedSpace

/-- A multiplicative curve on the additive real line is the exponential of its initial velocity. -/
theorem oneParameter_eq_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (f : ℝ → A) (X : A) (h₁ : f 0 = 1) (hadd : ∀ s t, f (s + t) = f s * f t)
    (hd : HasDerivAt f X 0) (t : ℝ) : f t = exp (t • X) := by
  have deriv_f (s : ℝ) : HasDerivAt f (f s * X) s := by
    have h₀ : HasDerivAt (fun u ↦ f s * f u) (f s * X) (s - s) := by
      simpa using hd.const_mul (f s)
    have h := h₀.comp_sub_const s s
    have e : (fun u : ℝ ↦ f s * f (u - s)) = f := by
      funext u
      rw [← hadd]
      congr 1
      ring
    change HasDerivAt (fun u ↦ f s * f (u - s)) _ s at h
    rwa [e] at h
  let F (s : ℝ) := f s * exp (s • -X)
  have deriv_F (s : ℝ) : HasDerivAt F 0 s := by
    have h := (deriv_f s).mul (hasDerivAt_exp_smul_const' (-X) s)
    simpa [F, Pi.mul_def, mul_assoc] using h
  have he := is_const_of_deriv_eq_zero (fun s ↦ (deriv_F s).differentiableAt)
    (fun s ↦ (deriv_F s).deriv) t 0
  change f t * exp (t • -X) = f 0 * exp ((0 : ℝ) • -X) at he
  simp [h₁] at he
  have prod : exp (t • -X) * exp (t • X) = 1 := by
    rw [smul_neg, ← exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl (t • X)).neg_left)
      (by simp [expSeries_radius_eq_top])
      (by simp [expSeries_radius_eq_top])]
    simp
  calc f t = f t * (exp (t • -X) * exp (t • X)) := by rw [prod, mul_one]
       _ = exp (t • X) := by rw [← mul_assoc, smul_neg, he, one_mul]

/-- A character taking the value one at the period has integral exponential frequency. -/
theorem periodic_character_eq_exp_int (f : ℝ → ℂ) (h₀ : f 0 = 1)
    (hadd : ∀ s t, f (s + t) = f s * f t) (hper : f 1 = 1) (hd : DifferentiableAt ℝ f 0) :
    ∃ k : ℤ, ∀ t : ℝ, f t = Complex.exp (t * (k * (2 * Real.pi * Complex.I))) := by
  have e := oneParameter_eq_exp f (deriv f 0) h₀ hadd hd.hasDerivAt
  have hperiod : Complex.exp (deriv f 0) = 1 := by
    simpa [hper, Complex.exp_eq_exp_ℂ] using (e 1).symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hperiod
  exact ⟨k, fun t ↦ by simpa [hk, Complex.real_smul, Complex.exp_eq_exp_ℂ] using e t⟩

/-- A differentiable character of the unit-period real circle lifts to an integral Fourier mode. -/
theorem circle_character_eq_exp_int (f : AddCircle (1 : ℝ) → ℂ) (hf : f 0 = 1)
    (hm : ∀ x y, f (x + y) = f x * f y)
    (hd : DifferentiableAt ℝ (fun t : ℝ ↦ f t) 0) :
    ∃ k : ℤ, ∀ t : ℝ, f t = Complex.exp (t * (k * (2 * Real.pi * Complex.I))) := by
  apply periodic_character_eq_exp_int (fun t : ℝ ↦ f t) (by simpa using hf) _ _ hd
  · intro s t
    simpa using hm (s : AddCircle (1 : ℝ)) (t : AddCircle (1 : ℝ))
  · simpa only [AddCircle.coe_period] using hf


end CatLib.LieTheory
