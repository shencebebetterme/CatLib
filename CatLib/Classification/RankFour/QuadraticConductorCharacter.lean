/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticCharacterConductor
public import CatLib.Classification.RankFour.QuadraticIntegerCoordinates

/-! # The discriminant divisor in the quadratic specialization of Lemma 3.6

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/
@[expose] public section
namespace CatLib.RankFour.QuadraticConductor
open CatLib ZMod

/-- The conductor of the even quadratic character acting on √m is divisible
by the positive fundamental discriminant of its quadratic field. -/
theorem fundamentalDiscriminant_dvd_character_conductor {N m : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (quad : χ.IsQuadratic) (even : χ.Even)
    (sf : Squarefree m) (_large : 1<m)
    (action : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ u : (ZMod N)ˣ,
      σ (stdAddChar (1:ZMod N))=stdAddChar (u:ZMod N) ∧ σ (Real.sqrt m:ℂ)=χ u*(Real.sqrt m:ℂ)) :
    fundamentalDiscriminant m ∣ χ.conductor := by
  obtain ⟨k,hk⟩ := QuadraticCharacter.conductor_eq_fundamentalDiscriminant_mul_sq sf χ quad even action
  exact Int.natCast_dvd_natCast.mp ⟨k^2,hk⟩

end CatLib.RankFour.QuadraticConductor
