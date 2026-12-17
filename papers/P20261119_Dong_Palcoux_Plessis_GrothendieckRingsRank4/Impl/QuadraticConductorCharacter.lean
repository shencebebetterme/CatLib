/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticCharacterConductor
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticIntegerCoordinates

/-! # The discriminant divisor in the quadratic specialization of Lemma 3.6 -/
@[expose] public section
namespace Papers.Rank4.QuadraticConductor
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

end Papers.Rank4.QuadraticConductor
