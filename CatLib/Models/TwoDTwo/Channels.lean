/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:44:10 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.IntegerChannels
public import CatLib.FusionCategory.FusionMultiplicity.Duality
public import CatLib.Models.TwoDTwo.Inverses

/-! # Unit and self-dual channels of the 2D2 model -/

@[expose] public section
namespace CatLib.TwoDTwo
open FusionMultiplicity Coeff

def channels : VariableSlots Label 2 where
  unit := 0
  multiplicity := multiplicity
  bound := by decide +kernel
  left := by decide +kernel
  right := by decide +kernel

abbrev rules := channels.rules

theorem triangle : symbols.Triangle channels := by
  unfold IntegerSymbols.Triangle
  decide +kernel

theorem unique_vacuum : ∀ a i, rules.allows a a rules.unit i =
    decide (i = rules.unitSlot) := by decide +kernel

private theorem vacuum_num : ∀ a : Label, channels.supported symbols.numerator
    a a a a rules.vacuum rules.vacuum =
    (if a = 0 then scale else if a = 1 then -scale else cup) := by decide +kernel

/-- The order-two object has negative vacuum entry. Each noninvertible
has vacuum entry `√5 - 2`, the inverse of its Frobenius–Perron dimension. -/
theorem vacuum (a : Label) :
    channels.supported (symbols.F value 2) a a a a rules.vacuum rules.vacuum =
    if a = 0 then 1 else if a = 1 then -1 else (t : ℂ) ^ 3 := by
  rw [evaluation.forward channels, vacuum_num]
  split
  · norm_num
  split
  · norm_num [scale, value, ground]
  have h : (t : ℂ) ^ 2 = 1 - (t : ℂ) := by exact_mod_cast t_sq
  norm_num [cup, value, ground]
  linear_combination (1 - (t : ℂ)) * h

theorem vacuum_ne (a : Label) :
    channels.supported (symbols.F value 2) a a a a rules.vacuum rules.vacuum ≠ 0 := by
  rw [vacuum]
  have h : (t : ℂ) ≠ 0 := by exact_mod_cast t_pos.ne'
  split_ifs <;> simp [h]

end CatLib.TwoDTwo
