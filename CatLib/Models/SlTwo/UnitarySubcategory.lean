/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:31:41 +08:00
-/
module

public import CatLib.Models.SlTwo.Adjoint
public import CatLib.FusionCategory.Grothendieck.UnitaryRealization
public import CatLib.FusionCategory.SubcategoryEquivalence.Restriction
public import CatLib.FusionCategory.Unitarity.Subcategory

/-! # Unitary realizations of the full and adjoint SU(2) fusion rings

Taking the inverse image under the forgetful equivalence keeps the actual
Hilbert spaces and relates their tensor product to the even tensor product
by a braided equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts numbered
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable (k : ℕ)
local instance hilbertNumbered : Fintype (SimpleClass (Hilbert k)) :=
  Fintype.ofEquiv _ (hilbertLabels k)

def unitaryRealization : FusionTable.UnitaryRealization.{1,0} (table_laws k) :=
  .ofTableEquivalence _ (labels k) (data k).categoryTable_eq (forgetBases k)

abbrev hilbertAdjoint : ClosedSimpleClasses ℂ (Hilbert k) :=
  ClosedSimpleClasses.comapEquivalence ℂ (forgetBases k) (adjoint k)

abbrev EvenHilbert := (hilbertAdjoint k).Category

@[instance_reducible] instance evenUnitary : UFC (EvenHilbert k) :=
  (hilbertAdjoint k).unitaryFusionCategory

abbrev evenForgetBases : EvenHilbert k ≌ EvenPart k :=
  ClosedSimpleClasses.restrictEquivalence ℂ (forgetBases k) (adjoint k)

example : (evenForgetBases k).functor.Braided := inferInstance

/-- The marked adjoint table at every level, including levels zero and one. -/
def unitaryEven : FusionTable.UnitaryRealization.{1,0} (evenTable_laws k) :=
  .ofTableEquivalence _ (evenLabels k) (even_categoryTable k) (evenForgetBases k)

theorem unitaryEven_labels (i : Fin (k / 2 + 1)) :
    SimpleClass.equivOfEquivalence (evenForgetBases k) ((unitaryEven k).labels i) = evenLabels k i :=
  FusionTable.UnitaryRealization.ofTableEquivalence_labels
    (evenTable_laws k) (evenLabels k) (even_categoryTable k)
    (evenForgetBases k) i

end CatLib.SlTwo.SU2
