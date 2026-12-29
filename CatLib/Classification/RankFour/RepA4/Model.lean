/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:13:40 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Rotation
public import CatLib.FusionCategory.Pointed.Braided.IsometricAction

/-! # The two braided categories with the A₄ fusion rule

Each is an equivariantization of a Klein group of lines by triality.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory LowRankPointed PointedBraiding AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable (b : Bool)

def triality : IsometricAction Three (cocycle b) where
  onDegrees := rotate
  isometry g a := by simp [diagonal]
  averaging := .power ⟨1,fun a => by rw [card_three,pow_one,pow_succ,Klein.square,one_mul]⟩

/-- The two braided models are indexed by the common spin on nonunit lines. -/
abbrev Model := (triality b).Model

end CatLib.RankFour.RepA4
