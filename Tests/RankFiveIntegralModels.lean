/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:33:07 +08:00
-/
module

import CatLib.Classification.RankFive.Integral.Realized

/-! # Actual integral models, including the two nonbraidable rules -/

noncomputable section
open CategoryTheory CatLib CatLib.RankFive FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u v

example {C : Type*} [Category* C] [FusionCategory ℂ C]
    (rank : Nat.card (SimpleClass C) = 5) (int : IsIntegralFusion (C := C) ℂ) :
    ∃! m, m ∈ integralTensorModels ∧ Relabels (categoryRule ℂ C) (table m) :=
  RankFive.Integral.classification.mp ⟨rank,int⟩

example : Nat.card (Quotient (FusionModel.ruleRelation RankFive.Integral.family.{u,v})) = 9 :=
  integral_rule_count

example {m : Model} (mem : m ∈ integralTensorModels) :
    ∃ P : Realization.{u,v} ℂ (table_laws m), IsIntegralFusion (C := P.C) ℂ :=
  (integral_realization_iff _).mpr ⟨m,mem,Relabels.refl _⟩

example : ¬ Nonempty (BraidedRealization.{1,0} ℂ (table_laws .lpr24)) :=
  ((integral_without_braiding _).mpr (.inr rfl)).2

example : ¬ Nonempty (BraidedRealization.{1,0} ℂ (table_laws .tyC4)) :=
  ((integral_without_braiding _).mpr (.inl rfl)).2

example : (table .lpr24).fpDim = (table .repS4).fpDim ∧
    ¬ (table .lpr24).Isomorphic (table .repS4) := by
  refine ⟨funext fun i => (Lpr24.table_character.fpDim_eq i).trans
    (IntegralRule.repS4.dimension_character.fpDim_eq i).symm,?_⟩
  exact fun h => (by decide : Model.lpr24 ≠ .repS4) (eq_of_isomorphic h)

example : (table .tyC4).fpDim = (table .tyKlein).fpDim ∧
    ¬ (table .tyC4).Isomorphic (table .tyKlein) := by
  refine ⟨funext fun i => (tyC4_character.fpDim_eq i).trans
    (IntegralRule.tyKlein.dimension_character.fpDim_eq i).symm,?_⟩
  exact fun h => (by decide : Model.tyC4 ≠ .tyKlein) (eq_of_isomorphic h)

example (m : Model) : Realization.{u,v} ℂ (table_laws m) :=
  (realization m).resize

example : Quotient (FusionModel.ruleRelation (Entry.Supported.{u,v} RankFive.entry)) ≃ Model :=
  Entry.ruleClasses RankFive.entry entries_separated (fun _ => Iff.rfl)
    (fun m => (realization m).resize.{u,v})

#print axioms RankFive.Integral.classification
#print axioms integral_coverage
#print axioms integral_realization_iff
#print axioms integral_rule_count
#print axioms integral_without_braiding
#print axioms Realization.resize_labels
