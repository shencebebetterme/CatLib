/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:18:01 +08:00
-/
module

import CatLib.Classification.RankFive.RepS4.Unitary

/-! # The two S₄ tensor classes and the forgetful map -/

noncomputable section
open CategoryTheory CatLib CatLib.RankFive CatLib.FusionTable CatLib.TensorCategory

example :
    Nat.card (Quotient (Realization.tensorSetoid.{1,0} ℂ (table_laws .repS4))) = 2 ∧
    Function.Bijective (BraidedRealization.forgetBraiding.{1,0} ℂ (table_laws .repS4)) ∧
    Function.Bijective (RibbonRealization.forgetRibbon.{1,0} ℂ (table_laws .repS4)) :=
  ⟨RepS4.card_tensor,RepS4.forgetBraiding_bijective,RepS4.forgetRibbon_bijective⟩

example (P : Realization ℂ (table_laws .repS4)) :
    (∃! b : Bool, IsTensorEquivalent ℂ P.C (RepS4.Model b)) ∧
      Nonempty (BraidedCategory P.C) :=
  ⟨RepS4.tensor_normal_form P.table_eq,RepS4.exists_braiding P.table_eq⟩

example (P : Realization ℂ (table_laws .repS4)) (σ : ℂ ≃+* ℂ) :
    (Realization.tensorSetoid ℂ (table_laws .repS4)).r P (P.conjugate σ) :=
  RepS4.tensor_conjugate P σ

example : ¬ IsTensorEquivalent ℂ (RepS4.Model true) (RepS4.Model false) := by
  rw [RepS4.tensor_model_iff (RepS4.model_table true).choose_spec,RepS4.model_parameter]
  norm_num [RankFour.RepA4.spin]

example : IsTensorEquivalent ℂ (RepS4.Model false) (FDRep ℂ IntegralRule.repS4.group) := by
  rw [RepS4.tensor_ordinary_iff (RepS4.model_table false).choose_spec,RepS4.model_parameter]
  rfl

example (P : RibbonRealization ℂ (table_laws .repS4)) :
    RepS4.binary.tensorInvariant P.toRealization =
      FusionCenter.twistScalar ℂ P.ribbon (P.labels 3) := by
  let := BraidedFusionCategory.ofExisting ℂ P.C
  exact RepS4.parameter_twist P.table_eq P.ribbon

example : UnitaryRealization.unitaryTensorCount (table_laws .repS4) = 2 :=
  RepS4.card_unitary

example (P : Realization ℂ (table_laws .repS4)) :
    Nonempty (GradedHilbert.UnitaryModel P.C) := RepS4.unitaryModel P

example (Q : UnitaryRealization (table_laws .repS4)) :
    ∃! b, ∃ (F : Q.C ⥤ (RepS4.unitaryRealization b).C) (_ : F.Monoidal),
      IsUnitaryMonoidalEquivalence F := RepS4.unitary_normal_form Q

#print axioms CatLib.RankFive.RepS4.unitary_labels
#print axioms CatLib.RankFive.RepS4.unitaryModel
#print axioms CatLib.RankFive.RepS4.unitary_normal_form
#print axioms CatLib.RankFive.RepS4.card_unitary
