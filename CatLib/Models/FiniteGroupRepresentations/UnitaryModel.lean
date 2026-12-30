/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:38:41 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Unitary
public import CatLib.FusionCategory.Unitarity.HilbertPresentation
public import CatLib.FusionCategory.Grothendieck.UnitaryRealization
public import CatLib.TensorCategory.Unitary.Modular

/-! # Marked unitary realizations of representation rings

For a specified numbering of the irreducible representations, the
unitary realization retains the numbering under the forgetful
equivalence. A matrix realization with the same tensor category is
available separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable (G : Type) [Group G] [Finite G]

instance UnitaryRep.unitaryBraided : UnitaryBraidedFusionCategory (UnitaryRep G) :=
  { (inferInstance : UFC (UnitaryRep G)) with
    braided := inferInstanceAs (BraidedCategory (UnitaryRep G))
    braiding_unitary := UnitaryRep.braiding_unitary }

/-- The matrix category of multiplicity spaces gives a unitary model
of every finite group representation category. -/
def unitaryModel : GradedHilbert.UnitaryModel (FDRep ℂ G) :=
  (GradedHilbert.UnitaryModel.ofUnitary (UnitaryRep G)).postcompose
    (UnitaryRep.braidedEquivalence G).equiv

variable {G} {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)
    (e : Fin n ≃ SimpleClass (FDRep ℂ G)) (p : categoryTable ℂ e = t)

/-- Equip the given representation table with a marked unitary fusion category. -/
def unitaryRealization : UnitaryRealization.{1,0} h :=
  UnitaryRealization.ofTableEquivalence h e p (UnitaryRep.braidedEquivalence G).equiv

theorem unitary_labels (i : Fin n) :
    SimpleClass.equivOfEquivalence (UnitaryRep.braidedEquivalence G).equiv
      ((unitaryRealization h e p).labels i) = e i :=
  UnitaryRealization.ofTableEquivalence_labels h e p (UnitaryRep.braidedEquivalence G).equiv i

end CatLib.FiniteGroupRepresentations
