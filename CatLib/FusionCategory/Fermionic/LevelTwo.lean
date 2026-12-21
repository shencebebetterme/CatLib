/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:58:03 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Two
public import CatLib.FusionCategory.Fermionic.EvenClosures

/-! # The sixteen closures of the level-two even sector -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

open SlTwo.SU2

theorem level_two : fusionGlobalFPDim (C := EvenPart 2) ℂ = 2 := by
  have h := even_half (k := 2) (by decide)
  rw [SlTwo.SU2.globalFPDim] at h
  norm_num [Real.sin_pi_div_four,div_pow] at h
  linarith

/-- Proposition 3.11 and Theorem 3.16 at m = 0. The level-two even sector
and sVec share a unitary model and the same sixteen ribbon classes. -/
theorem sVec_sixteen :
    ∃ (B : SuperWitt.Model ℂ) (_c : CStarCategory B.C) (_u : UnitaryMonoidalCategory B.C),
      Nonempty (LinearBraidedEquivalence ℂ (SVec ℂ) B.C) ∧
      Nonempty (LinearBraidedEquivalence ℂ (EvenPart 2) B.C) ∧
      ∃ U, Sixteen (B := B) U := by
  obtain ⟨B,⟨e⟩,c,u,h⟩ := ambient_extends (k := 2) (m := 0) rfl
  have d := (fusionGlobalFPDim_equivalence ℂ e.equiv).symm.trans level_two
  exact ⟨B,c,u,sVec_of_two d,⟨e⟩,h.two d⟩

end CatLib.Fermionic
