/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:41:47 +08:00
-/
module

import CatLib.Classification.GroupUnitary

/-! # Unitary representation models and the fourteen group rows in ranks two to five -/

noncomputable section
open CategoryTheory CatLib CatLib.FiniteGroupRepresentations CatLib.TensorCategory

variable (G : Type) [Group G] [Finite G]

example : ∃ (D : Type 1) (_ : Category.{0} D) (_ : UnitaryFusionCategory D),
    IsTensorEquivalent ℂ D (FDRep ℂ G) := FiniteGroupRepresentations.exists_unitary G

example : UnitaryBraidedFusionCategory (UnitaryRep G) := inferInstance

example {X Y : UnitaryRep G} (f : X ⟶ Y) :
    UnitaryRep.linear (dagger f) = LinearMap.adjoint (UnitaryRep.linear f) :=
  UnitaryRep.linear_dagger f

example : GradedHilbert.UnitaryModel (FDRep ℂ G) := unitaryModel G

example (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    CatLib.Unitary.IsUnitary (GradedHilbert.UnitaryModel.ofUnitary C).tensorEquivalence.functor :=
  GradedHilbert.UnitaryModel.ofUnitary_isUnitary C

example : FusionTable.UnitaryRealization.{1,0} (RankTwo.table_laws 0) := RankTwo.parity_unitary
example : FusionTable.UnitaryRealization.{1,0} (RankThree.table_laws .pointed) :=
  RankThree.cyclic_unitary
example : FusionTable.UnitaryRealization.{1,0} (RankThree.table_laws .repS3) :=
  RankThree.repS3_unitary
example : FusionTable.UnitaryRealization.{1,0} RankFour.Model.cyclicFour.table_laws :=
  RankFour.cyclicFour_unitary
example : FusionTable.UnitaryRealization.{1,0} RankFour.Model.kleinFour.table_laws :=
  RankFour.kleinFour_unitary
example : FusionTable.UnitaryRealization.{1,0} RankFour.Model.repD10.table_laws :=
  RankFour.repD10_unitary
example : FusionTable.UnitaryRealization.{1,0} RankFour.Model.repA4.table_laws :=
  RankFour.repA4_unitary

example (r : RankFive.IntegralRule) :
    FusionTable.UnitaryRealization.{1,0} (RankFive.table_laws r.model) := r.unitary

example (r : RankFive.IntegralRule) (i : Fin 5) :
    SimpleClass.equivOfEquivalence (UnitaryRep.braidedEquivalence r.group).equiv
      (r.unitary.labels i) = r.ribbon.labels i := r.unitary_labels i

#print axioms CatLib.FiniteGroupRepresentations.exists_unitary
#print axioms CatLib.FiniteGroupRepresentations.unitaryModel
#print axioms CatLib.FiniteGroupRepresentations.UnitaryRep.braiding_unitary
#print axioms CatLib.GradedHilbert.UnitaryModel.nonempty_iff
#print axioms CatLib.RankFive.IntegralRule.unitary_labels
#print axioms CatLib.RankFour.kleinFour_unitary
