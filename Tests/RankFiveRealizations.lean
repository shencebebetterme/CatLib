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

example : Nat.card (Quotient
    (FusionModel.ruleRelation (Entry.Supported.{1,0} RankFive.entry))) = 17 :=
  RankFive.catalog_count

example : Nat.card (Quotient
    (FusionModel.ruleRelation (Entry.Supported.{1,0} LowRankRules.entry))) = 39 :=
  LowRankRules.catalog_count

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
#print axioms CatLib.RankFive.catalog_count
#print axioms CatLib.LowRankRules.catalog_count
#print axioms CatLib.IzumiXu.Reflection.catalog
#print axioms CatLib.IzumiXu.Reflection.global_dimension
#print axioms CatLib.IzumiXu.Reflection.fpDim
