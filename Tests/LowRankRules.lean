/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:51:49 +08:00
-/
module

public import CatLib.Classification.LowRankRules

/-! # Joint coverage of actual categories with ranks two through five -/

open CategoryTheory CatLib CatLib.LowRankRules
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

example : Fintype.card Row = 39 ∧ Fintype.card {a // braidAllowed a} = 25 :=
  row_counts

example : Nat.card (Quotient ruleSetoid.{0,1}) = 25 := braided_count

example (C : Type*) [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! a : {i // braidAllowed i},
      FusionTable.Relabels (categoryRule ℂ C) (entry a.val).table :=
  braided_classification lo hi

example (a : Row) :
    Nonempty (FusionTable.RibbonRealization.{1,0} ℂ (entry a).laws) ↔
      Nonempty (FusionTable.BraidedRealization.{1,0} ℂ (entry a).laws) :=
  (ribbon_iff a).trans (braided_iff a).symm

#print axioms CatLib.LowRankRules.separated
#print axioms CatLib.LowRankRules.braided_classification
#print axioms CatLib.LowRankRules.braided_count
#print axioms CatLib.LowRankRules.ribbon_iff
