/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:40:00 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.TensorClasses
public import CatLib.FusionCategory.Grothendieck.UnitaryForget
public import CatLib.FusionCategory.Pointed.UnitaryEquivariantization

/-! # Unitary realizations of the two S₄ tensor classes

The two triangle actions preserve the spins on their respective Klein
categories. Their equivariantizations give the two unitary classes, with
the numbering used by the tensor classification.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open CategoryTheory FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
local notation "laws" => RankFive.table_laws RankFive.Model.repS4

/-- The two Hilbert models, indexed by the sign of the triplet parameter. -/
def hilbert (b : Bool) : GradedHilbert.UnitaryModel (Model b) :=
  (symmetry b).unitaryModel

def unitaryRealization (b : Bool) : UnitaryRealization.{1,0} laws :=
  .ofTableEquivalence _ (model_table b).choose (model_table b).choose_spec
    (hilbert b).tensorEquivalence

theorem unitary_labels (b : Bool) (j : Fin 5) :
    SimpleClass.equivOfEquivalence (hilbert b).tensorEquivalence
      ((unitaryRealization b).labels j) = (model_table b).choose j :=
  UnitaryRealization.ofTableEquivalence_labels laws (model_table b).choose
    (model_table b).choose_spec (hilbert b).tensorEquivalence j

/-- Neither a braiding nor a positivity hypothesis is needed on the input. -/
theorem unitaryModel (P : Realization ℂ laws) :
    Nonempty (GradedHilbert.UnitaryModel P.C) := by
  obtain ⟨b, e, _⟩ := tensor_normal_form P.table_eq
  exact e.unitaryModel_iff.mpr ⟨hilbert b⟩

theorem unitary_normal_form (Q : UnitaryRealization laws) :
    ∃! b, ∃ (F : Q.C ⥤ (hilbert b).Category) (_ : F.Monoidal),
      IsUnitaryMonoidalEquivalence F := by
  simp_rw [GradedHilbert.UnitaryModel.unitaryEquivalence_iff]
  exact tensor_normal_form Q.toRealization.table_eq

theorem card_unitary : UnitaryRealization.unitaryTensorCount laws = 2 :=
  (UnitaryRealization.unitaryTensorCount_eq_of_all laws unitaryModel).trans card_tensor

end CatLib.RankFive.RepS4
