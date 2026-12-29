/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:36:49 +08:00
-/
module

public import CatLib.Models.RankFive.Lpr24.Symbols
public import CatLib.FusionCategory.FusionMultiplicity.IntegerChannels
public import CatLib.FusionCategory.FusionMultiplicity.LineDuality

/-! # Vacuum channels and the dual pair of dimension three -/

@[expose] public section
namespace CatLib.RankFive.Lpr24
open FusionMultiplicity Cyclotomic24

def channels : VariableSlots Label 1 where
  unit := 0
  multiplicity := multiplicity
  bound := by decide +kernel
  left := by decide +kernel
  right := by decide +kernel

abbrev rules := channels.rules

theorem triangle : symbols.Triangle channels := by
  unfold IntegerSymbols.Triangle
  decide +kernel

theorem dual_involutive : Function.Involutive dual := by
  unfold Function.Involutive
  decide +kernel

theorem unique_vacuum : ∀ a i, rules.allows (dual a) a rules.unit i =
    decide (i = rules.unitSlot) := by decide +kernel

/-- Six times the common forward and inverse zigzag coefficient. -/
private def cup : Label → ℤ := ![6, 6, 3, 2, 2]

private theorem vacuum_entries : ∀ a : Label,
    channels.supported symbols.numerator a (dual a) a a rules.vacuum rules.vacuum =
      integer (cup a) 0 ∧
    channels.supported symbols.inverseNumerator (dual a) a (dual a) (dual a)
      rules.vacuum rules.vacuum = integer (cup a) 0 := by decide +kernel

theorem vacuum (a : Label) :
    channels.supported (symbols.F Sparse.val 6) a (dual a) a a rules.vacuum rules.vacuum =
      (dimension a : ℂ)⁻¹ := by
  rw [evaluation.forward channels, (vacuum_entries a).1]
  fin_cases a <;> norm_num [cup, dimension, integer, Sparse.val_term, Radical.basis]

theorem vacuum_ne (a : Label) :
    channels.supported (symbols.F Sparse.val 6) a (dual a) a a rules.vacuum rules.vacuum ≠ 0 := by
  rw [vacuum]
  have h : ∀ x, dimension x ≠ 0 := by decide +kernel
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (h a))

theorem snake (a : Label) :
    channels.supported (symbols.G Sparse.val 6) (dual a) a (dual a) (dual a)
        rules.vacuum rules.vacuum =
      channels.supported (symbols.F Sparse.val 6) a (dual a) a a rules.vacuum rules.vacuum := by
  rw [evaluation.forward channels, evaluation.inverse channels,
    (vacuum_entries a).1, (vacuum_entries a).2]

end CatLib.RankFive.Lpr24
