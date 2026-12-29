/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:13:32 +08:00
-/
module

public import CatLib.Classification.Pointed.Realizations
public import CatLib.Classification.Modular.RankClasses

/-! # The nondegenerate block of each pointed realization space

The classifying set is restricted by the metric cutoff. The result counts
all modular realizations of the group rules, including decomposable ones.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Shape
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (s : Shape)

theorem nondegenerate_ribbon (P : BraidedRealization.Nondegenerate.{1,0} s.rule.entry.laws) :
    Nonempty (RibbonStructure P.val.C) :=
  s.admits_ribbon P.val

theorem nondegenerate_classified :
    ClassifiedBy (BraidedRealization.nondegenerateSetoid.{1,0} s.rule.entry.laws)
      (fun P => (s.braided_realization P.val).choose) (fun i => i.val < s.formCount) := by
  apply s.all_braided_classified.subfamily
  intro P
  let := PointedFusionCategory.ofExisting ℂ P.C (s.pointed P.toRealization)
  exact s.preNondegenerate_iff P.C (s.braided_realization P).choose_spec.1

theorem modular_classified :
    ClassifiedBy (RibbonRealization.modularSetoid.{1,0} s.rule.entry.laws)
      (fun P => (s.ribbon_realization P.val).choose) (fun a => a.1.val < s.formCount) := by
  apply s.all_ribbon_classified.subfamily
  intro P
  let := PointedFusionCategory.ofExisting ℂ P.C (s.pointed P.toRealization)
  exact s.preModular_iff P.C P.ribbon (s.ribbon_realization P).choose_spec.1

theorem nondegenerate_card :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} s.rule.entry.laws)) =
      s.formCount := by
  rw [Nat.card_congr s.nondegenerate_classified.classesEquiv, Nat.card_eq_fintype_card]
  cases s <;> decide +kernel

theorem modular_card :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} s.rule.entry.laws)) =
      Fintype.card s.Index := by
  rw [Nat.card_congr s.modular_classified.classesEquiv, Nat.card_eq_fintype_card]
  cases s <;> decide +kernel

/-- Counts of nondegenerate braided and modular ribbon equivalence classes
for each of the five group rules. -/
def modularCounts : ℕ × ℕ :=
  (Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} s.rule.entry.laws)),
   Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} s.rule.entry.laws)))

theorem exact_modular_counts :
    cyclicTwo.modularCounts = (2,4) ∧
    cyclicThree.modularCounts = (2,2) ∧
    cyclicFour.modularCounts = (4,8) ∧
    kleinFour.modularCounts = (5,15) ∧
    cyclicFive.modularCounts = (2,2) := by
  simp only [modularCounts, nondegenerate_card, modular_card]
  decide +kernel

end CatLib.LowRankPointed.Shape
