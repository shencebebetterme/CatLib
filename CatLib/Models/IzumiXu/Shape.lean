/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:21:26 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Blocks
public import CatLib.Models.IzumiXu.Channels

/-! # Near-group coordinates on the two Izumi–Xu rows -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

abbrev Group := Fin 3
abbrev Slots := Fin s.mult
abbrev Solution := (rules s).Recoupling ℂ

def shape : NearGroup (rules s) Group where
  line := Fin.castSucc
  star := 3
  zero := rfl
  inj := Fin.castSucc_injective _
  ne := by decide
  cover := by decide
  gg := by cases s <;> decide +kernel
  gx := by cases s <;> decide +kernel
  xg := by cases s <;> decide +kernel
  xxg := by cases s <;> decide +kernel
  xxx := by cases s <;> decide +kernel

end CatLib.IzumiXu.Classification
