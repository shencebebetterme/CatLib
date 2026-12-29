/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:32:41 +08:00
-/
module

import CatLib.Classification.RankFive.QuadraticSector

/-! # The excluded small codegrees in the two character tables -/

open CategoryTheory CatLib CatLib.RankFive
open CatLib.CharacterProjector CatLib.IntrinsicSphericalization CatLib.BalancedCover
open scoped CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5) (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => (signedGrothendieckRing C →+* ℂ)

include rank irr

example (deg : Module.finrank ℚ (dimensionField C) = 4)
    (χ : GrothendieckRing C →+* ℂ) (rational : ∀ σ : G, σ.toRingHom.comp χ = χ) :
    dualCodegree χ ≠ 2 ∧ dualCodegree χ ≠ 3 := by
  constructor
  · intro h
    exact (by decide : ¬ 4 ≤ (2 : ℕ))
      (four_le_ordinary_four rank irr deg χ rational 2 (by simpa using h))
  · intro h
    exact (by decide : ¬ 4 ≤ (3 : ℕ))
      (four_le_ordinary_four rank irr deg χ rational 3 (by simpa using h))

example [Fintype (SimpleClass (Cover C))] (deg : Module.finrank ℚ (dimensionField C) = 2)
    (ψ : K) (nonrat : ∃ τ : G, τ (signedQuotientCodegree C ψ) ≠ signedQuotientCodegree C ψ)
    (other : ∀ τ : G, τ.toRingHom.comp (signedDimensionCharacter C) ≠ ψ)
    (χ : K) (rational : ∀ σ : G, σ.toRingHom.comp χ = χ) :
    signedQuotientCodegree C χ ≠ 2 := by
  intro h
  exact (by decide : ¬ 3 ≤ (2 : ℕ))
    (three_le_signed_two rank irr deg ψ nonrat other χ rational 2 (by simpa using h))

#print axioms four_le_ordinary_four
#print axioms three_le_signed_two
