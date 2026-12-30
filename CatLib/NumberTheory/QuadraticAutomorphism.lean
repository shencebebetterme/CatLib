/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:15:56 +08:00
-/
module

public import CatLib.NumberTheory.FixedIntegers

/-! # Moving a square root of a nonsquare integer by a complex automorphism -/

@[expose] public section
namespace CatLib

theorem exists_aut_of_nonsquare {x : ℂ} {n : ℤ} (sq : x ^ 2 = (n : ℂ)) (h : ¬ IsSquare n) :
    ∃ σ : ℂ ≃+* ℂ, σ x ≠ x := by
  by_contra! fixed
  have a : IsIntegral ℤ x :=
    IsIntegral.of_pow (n := 2) (by decide) (by rw [sq]; exact isIntegral_intCast n)
  obtain ⟨k,rfl⟩ := integer_of_fixed_complex a fun σ => fixed σ.toRingEquiv
  have e : k ^ 2 = n := by exact_mod_cast sq
  exact h ⟨k,by rw [← e,pow_two]⟩

end CatLib
