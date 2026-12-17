/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:28:24 +08:00
-/
module

public import CatLib.Models.Ising.ModularData

/-! # Unitarity of the Ising exchange and twist phases -/

@[expose] public section
noncomputable section
namespace CatLib.Ising

/-- Conjugation inverts the phase of a sixteenth root of unity. -/
theorem star_ζ : star ζ = ζ⁻¹ := by
  apply (Complex.inv_eq_conj _).symm
  simp [ζ, Complex.norm_exp]

theorem braiding_phase (a b c : Label) (h : fusion a b c) :
    star (braiding a b c) = (braiding a b c)⁻¹ := by
  simp [braiding, rSymbol, h, value, star_ζ, inv_pow]

theorem twist_phase (a : Label) : star (twist a : ℂ) = (twist a : ℂ)⁻¹ := by
  change star (ζ ^ twistExponent a) = (ζ ^ twistExponent a)⁻¹
  rw [star_pow, star_ζ, inv_pow]

theorem dimension_positive (a : Label) : ∃ d : ℝ, 0 < d ∧ dimension a = (d : ℂ) := by
  by_cases h : a = 2
  · exact ⟨Real.sqrt 2, by positivity, h ▸ dimension_spin⟩
  · exact ⟨1, zero_lt_one, by simp [dimension, h]⟩

end CatLib.Ising
