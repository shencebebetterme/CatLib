/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:39:39 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Classes
public import CatLib.FusionCategory.Grothendieck.UnitaryForget
public import CatLib.FusionCategory.Pointed.UnitaryEquivariantization

/-! # Unitary realizations of the two A₄ tensor classes

Both triality actions on twisted Klein categories have Hilbert
equivariantizations. The two signs of the triplet pairing therefore
distinguish unitary tensor classes as well. Only the positive class
admits a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
local notation "laws" => RankFour.Model.repA4.table_laws

namespace Triality
variable (i : ZMod 2)

/-- The presentation uses the given cyclic action, for both choices of associator. -/
def unitaryModel : GradedHilbert.UnitaryModel (Model i) :=
  PointedFusionCategory.unitaryEquivariantization (C := Plane i) (lines i).isPointed Three

def unitaryRealization : UnitaryRealization.{1,0} laws :=
  .ofTableEquivalence _ (labels i) (table i) (unitaryModel i).tensorEquivalence

theorem unitary_labels (j : Fin 4) :
    SimpleClass.equivOfEquivalence (unitaryModel i).tensorEquivalence
      ((unitaryRealization i).labels j) = labels i j :=
  UnitaryRealization.ofTableEquivalence_labels laws (labels i) (table i)
    (unitaryModel i).tensorEquivalence j

theorem unitary_braidable_iff :
    Nonempty (BraidedCategory (unitaryRealization i).C) ↔ i = 0 := by
  have t := (unitaryModel i).tensorEquivalent
  rw [RepA4.braidable_iff (unitaryRealization i).toRealization.table_eq,
    ← braidable_iff i, RepA4.braidable_iff (table i)]
  exact ⟨fun e => t.symm.trans e, fun e => t.trans e⟩

end Triality

/-- Unitarization of every unbraided realization in any universes. -/
theorem unitaryModel (P : Realization ℂ laws) :
    Nonempty (GradedHilbert.UnitaryModel P.C) := by
  obtain ⟨i, e, _⟩ := tensor_normal_form P.table_eq
  exact e.unitaryModel_iff.mpr ⟨Triality.unitaryModel i⟩

theorem unitary_normal_form (Q : UnitaryRealization laws) :
    ∃! i, ∃ (F : Q.C ⥤ (Triality.unitaryModel i).Category) (_ : F.Monoidal),
      IsUnitaryMonoidalEquivalence F := by
  simp_rw [GradedHilbert.UnitaryModel.unitaryEquivalence_iff]
  exact tensor_normal_form Q.toRealization.table_eq

theorem card_unitary : UnitaryRealization.unitaryTensorCount laws = 2 :=
  (UnitaryRealization.unitaryTensorCount_eq_of_all laws unitaryModel).trans card_tensor

end CatLib.RankFour.RepA4
