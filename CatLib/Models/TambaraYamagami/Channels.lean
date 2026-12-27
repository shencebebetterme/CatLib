/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:16:50 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Table
public import CatLib.FusionCategory.FusionMultiplicity.Associator

/-! # The multiplicity spaces of the Tambara–Yamagami rules

We use a single slot per channel. The general multiplicity API permits independent
forward and inverse associator matrices, as required for non-real bicharacters.
-/

@[expose] public section

universe z

namespace CatLib.TambaraYamagami

open FusionMultiplicity

/-- The unit is `.grp 0` and the sole slot `()` is present precisely when `fusion a b c ≠ 0`. -/
def rules (A : Type z) [AddGroup A] [DecidableEq A] : Rules (Label A) Unit where
  unit := .grp 0
  unitSlot := ()
  allows a b c _ := decide (fusion a b c ≠ 0)
  unit_left a c i := by simp
  unit_right a c i := by simp

variable {A : Type z} [AddGroup A] [DecidableEq A]

@[simp] theorem rules_allows (a b c : Label A) (i : Unit) :
    (rules A).allows a b c i ↔ fusion a b c ≠ 0 := by
  simp [rules]

/-- The unique possible channel has multiplicity `0` or `1`. -/
theorem fusion_eq_one_of_ne_zero {a b c : Label A} (h : fusion a b c ≠ 0) :
    fusion a b c = 1 := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Counting the allowed slots recovers the original integral fusion rule. -/
theorem slots_card (a b c : Label A) :
    Fintype.card {i : Unit // (rules A).allows a b c i} = fusion a b c := by
  by_cases h : fusion a b c = 0
  · simp [h]
  · simp [Fintype.card_subtype, fusion_eq_one_of_ne_zero h]

/-- In the group sector the dual of `.grp a` is `.grp (-a)`. The extra line is self-dual. -/
theorem vacuum_unique (a : Label A) (i : Unit) :
    (rules A).allows (dual a) a (rules A).unit i = decide (i = (rules A).unitSlot) := by
  simp [rules, fusion_unit_coeff]

end CatLib.TambaraYamagami
