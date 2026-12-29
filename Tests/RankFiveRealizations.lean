/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:14:43 +08:00
-/
module

public import CatLib.Classification.RankFive.Realizations

/-! # Existence and recognition of the rank-five models -/

open CategoryTheory CatLib FusionTable

example (m : RankFive.Model) :
    Nonempty (Realization.{1,0} ℂ (RankFive.table_laws m)) :=
  RankFive.realized m

universe u v

example : Nat.card (FusionModel.RuleClasses.{u,v} 5) = 17 :=
  RankFive.rule_count

example : Nat.card (Quotient (FusionModel.ruleRelation LowRankRules.family.{u,v})) = 39 :=
  LowRankRules.rule_count

example {t : FusionTable 5} {a d} (h : t.Laws a d) :
    Nonempty (Realization.{u,v} ℂ h) ↔ ∃! m, t.Isomorphic (RankFive.table m) :=
  RankFive.realization_iff h

example {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d) (l : 2 ≤ n) (r : n ≤ 5) :
    (Entry.candidates LowRankRules.entry t).Nonempty ↔ Nonempty (Realization.{u,v} ℂ h) :=
  LowRankRules.candidates_iff h l r

example (m : RankFive.Model) :
    Entry.candidates LowRankRules.entry (RankFive.table m) = {LowRankRules.Row.five m} :=
  Entry.candidates_singleton _ LowRankRules.separated (.refl _)

example : Nat.card (Quotient LowRankRules.ruleSetoid.{1,0}) = 25 :=
  LowRankRules.braided_count

example (m : RankFive.Model) (h : (RankFive.table m).multiplicity = 4) :
    ∃ P : Realization.{1,0} ℂ (RankFive.table_laws m),
      Nonempty (GradedHilbert.UnitaryModel P.C) :=
  NearGroupFour.maximal_multiplicity m h

open scoped CatLib.IzumiXu.Reflection in
example : fusionGlobalFPDim (C := IzumiXu.Reflection.Fixed) ℂ =
    48 + 24 * Real.sqrt 3 := IzumiXu.Reflection.global_dimension

#print axioms CatLib.RankFive.realized_of_isomorphic
#print axioms CatLib.RankFive.eq_of_equivalent
#print axioms CatLib.RankFive.realization_iff
#print axioms CatLib.LowRankRules.candidates_iff
#print axioms CatLib.RankFive.rule_count
#print axioms CatLib.LowRankRules.rule_count
#print axioms CatLib.IzumiXu.Reflection.catalog
#print axioms CatLib.IzumiXu.Reflection.global_dimension
#print axioms CatLib.IzumiXu.Reflection.fpDim

-- The based ring X² = 1 + 2X is associative and has no model.
set_option maxHeartbeats 1000000 in
example : ¬ Nonempty (Realization.{u,v} ℂ (RankTwo.table_laws 2)) := by
  rw [← LowRankRules.candidates_iff _ (by decide) (by decide)]
  have empty : Entry.candidates LowRankRules.entry (RankTwo.table 2) = ∅ := by decide +kernel
  simp [empty]

-- The test also accepts an actual category outside the braidable sublist.
example : (Entry.candidates LowRankRules.entry (RankFive.table .lpr12)).Nonempty :=
  (LowRankRules.candidates_iff (RankFive.table_laws .lpr12) (by decide) (by decide)).mpr
    (RankFive.realized .lpr12)
