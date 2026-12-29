/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:46:30 +08:00
-/
module

public import CatLib.Models.IzumiXu.Symbols
public import CatLib.FusionCategory.FusionMultiplicity.IntegerChannels

/-! # Channels for the three invertible lines and the Izumi–Xu generator -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu
open FusionMultiplicity Coeff

variable (s : Branch)

def channels : VariableSlots Label s.mult where
  unit := 0
  multiplicity := rule s
  bound := by cases s <;> decide +kernel
  left := by cases s <;> decide +kernel
  right := by cases s <;> decide +kernel

abbrev rules := (channels s).rules

theorem triangle : (symbols s).Triangle (channels s) := by
  cases s <;> unfold IntegerSymbols.Triangle <;> decide +kernel

def dual (a : Label) : Label := if a.val < 3 then ⟨(3-a.val)%3,by omega⟩ else a

theorem involutive : Function.Involutive dual := by unfold Function.Involutive; decide +kernel

theorem vacuum_num : ∀ a : Label,
    (channels s).supported (symbols s).numerator a (dual a) a a (0,0,0) (0,0,0) =
      (if a = 3 then (((0,24),0),0) else scale) ∧
    (channels s).supported (symbols s).inverseNumerator (dual a) a (dual a) (dual a) (0,0,0) (0,0,0) =
      (channels s).supported (symbols s).numerator a (dual a) a a (0,0,0) (0,0,0) := by
  cases s <;> decide +kernel

theorem vacuum_unique : ∀ a i, (rules s).allows (dual a) a (rules s).unit i =
    decide (i = (rules s).unitSlot) := by
  cases s <;> decide +kernel

end CatLib.IzumiXu
