/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:35:11 +08:00
-/
module

public import CatLib.Algebra.Bicharacter
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.Complex.Basic

/-! # Values of finite symmetric bicharacters -/

@[expose] public section
namespace CatLib.IsSymmetricBicharacter

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- A bicharacter value has order dividing `|A|`. -/
theorem pow_card {k : Type*} [CommMonoid k] (χ : A → A → kˣ)
    [IsSymmetricBicharacter χ] (a b : A) : (χ a b : k) ^ Fintype.card A = 1 := by
  change (character χ a b) ^ Fintype.card A = 1
  rw [← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,AddChar.map_zero_eq_one]

variable (χ : A → A → ℂˣ) [IsSymmetricBicharacter χ] (a b : A)

theorem norm_value : ‖(χ a b : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (pow_card χ a b) Fintype.card_pos.ne'

theorem star_value : star (χ a b : ℂ) = (χ a b : ℂ)⁻¹ :=
  (Complex.inv_eq_conj (norm_value χ a b)).symm

end CatLib.IsSymmetricBicharacter
