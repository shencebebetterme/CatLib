/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:44:11 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Cyclic
public import CatLib.Models.TambaraYamagami.ClassificationTheorem
public import CatLib.Models.TambaraYamagami.IsingParameter

/-! # The two order-two Tambara–Yamagami categories

Nondegeneracy forces the bicharacter on the two nonidentity arguments
to take the value -1. The scalar has exactly two choices, distinguished
even up to ordinary linear tensor equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory

/-- There is only one nondegenerate bicharacter on the cyclic group of order two. -/
theorem eq_cyclicBicharacter_two (χ : ZMod 2 → ZMod 2 → ℂˣ) [IsNondegenerateBicharacter χ] :
    χ = cyclicBicharacter 2 :=
  (eq_isingPairing χ).trans (eq_isingPairing (cyclicBicharacter 2)).symm

theorem eq_cyclicTau_two (χ : ZMod 2 → ZMod 2 → ℂˣ) (τ : ℂ) [IsParameterPair χ τ] :
    ∃ ε : ℤˣ, τ = cyclicTau 2 ε := by
  have eq := IsParameterPair.card_mul_sq (χ := χ) (τ := τ)
  have ref := IsParameterPair.card_mul_sq (χ := cyclicBicharacter 2) (τ := cyclicTau 2 1)
  rw [ZMod.card] at eq ref
  have sq : τ^2 = (cyclicTau 2 1)^2 := by linear_combination (eq - ref) / 2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with same | neg
  · exact ⟨1,same⟩
  · refine ⟨-1,neg.trans ?_⟩; simp [div_eq_mul_inv]

/-- The two signs really are inequivalent as linear tensor categories. -/
theorem cyclic_two_equivalent_iff (ε δ : ℤˣ) :
    (∃ e : Category (cyclicBicharacter 2) (cyclicTau 2 ε) ≌
      Category (cyclicBicharacter 2) (cyclicTau 2 δ), Nonempty e.functor.Monoidal ∧ e.functor.Linear ℂ)
    ↔ ε = δ := by
  rw [equivalent_iff]
  constructor
  · rintro ⟨eq,_⟩
    apply Units.ext
    have h : ((δ : ℤ) : ℂ) = ((ε : ℤ) : ℂ) :=
      (div_left_inj' (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' :
        (Real.sqrt 2 : ℂ) ≠ 0)).mp eq
    exact_mod_cast h.symm
  · rintro rfl
    exact ⟨rfl,AddEquiv.refl _,fun _ _ => rfl⟩

end CatLib.TambaraYamagami
