/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:43:46 +08:00
-/
module

public import CatLib.TwoCategory.Diagram.Operations
public import CatLib.TwoCategory.Unitary.Modification

/-! # Equivalences with unitary naturality are detected pointwise

In a C*-bicategory a strong transformation with unitary naturality squares
is an equivalence of this kind exactly when each component is an
equivalence. We keep the original transformation and all inverse
1-cells. Only the naturality constraints of the inverse and the unit and
counit modifications change. The source bicategory is arbitrary.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.UnitaryTransformation
open CategoryTheory Bicategory Pseudofunctor DaggerBicategory CStarCategory
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {J B : Type*} [Bicategory J] [Bicategory B] {F G : J ⥤ᵖ B}

/-- The two naturality constraints are unitary, and the unit and
counit are unitary modifications component by component. -/
structure IsUnitaryEquivalence [∀ x y : B, DaggerCategory (x ⟶ y)]
    (E : Bicategory.Equivalence F G) : Prop where
  forward : unitaryNaturality F G E.hom
  inverse : unitaryNaturality G F E.inv
  unit (j : J) : IsUnitaryIso (isoAt E.unit j)
  counit (j : J) : IsUnitaryIso (isoAt E.counit j)

variable [∀ x y : B, Preadditive (x ⟶ y)] [∀ x y : B, Linear ℂ (x ⟶ y)]
  [∀ x y : B, CStarCategory (x ⟶ y)] [CStarBicategory B]

namespace Inverse
variable (E : Bicategory.Equivalence F G)

/-- Remove the positive part of the counit by a change of comparison
on the inverse, using cancellation by the forward equivalence. -/
def change (j : J) : E.inv.app j ≅ E.inv.app j :=
  (E.appEquivalence j).cancelRightIso
    (isoAt E.counit j ≪≫ (phase (isoAt E.counit j)).symm)

/-- Only the naturality squares of the inverse are changed. -/
def adjusted : G ⟶ F := Gray.Loop.replace E.inv E.inv.app (change E)

def correction : E.inv ≅ adjusted E := Gray.Loop.replaceIso E.inv E.inv.app (change E)

def counit : adjusted E ≫ E.hom ≅ 𝟙 G :=
  whiskerRightIso (correction E).symm E.hom ≪≫ E.counit

omit [CStarBicategory B] in
theorem counit_eq_phase (j : J) : isoAt (counit E) j = phase (isoAt E.counit j) := by
  have t : (change E j).hom ▷ E.hom.app j =
      (isoAt E.counit j).hom ≫ (phase (isoAt E.counit j)).inv :=
    (E.appEquivalence j).cancelRightIso_hom_whiskerRight _
  apply Iso.ext
  change (change E j).inv ▷ E.hom.app j ≫ (isoAt E.counit j).hom = _
  rw [← cancel_epi ((change E j).hom ▷ E.hom.app j),hom_inv_whiskerRight_assoc,
    t,Category.assoc,Iso.inv_hom_id,Category.comp_id]

omit [CStarBicategory B] in
theorem counit_unitary (j : J) : IsUnitaryIso (isoAt (counit E) j) := by
  rw [counit_eq_phase]
  exact phase_unitary _

theorem naturality (u : unitaryNaturality F G E.hom) : unitaryNaturality G F (adjusted E) :=
  of_comp u (fun j => (E.appEquivalence j).isEquivalence)
    (of_unitary_components (counit E) (counit_unitary E) (identity G).property)

variable (u : unitaryNaturality F G E.hom)

/-- After the change of inverse its unit can be replaced by its phase. -/
def unit : 𝟙 F ≅ E.hom ≫ adjusted E :=
  polarIso (E.unit ≪≫ whiskerLeftIso E.hom (correction E))
    (identity F).property (comp ⟨E.hom,u⟩ ⟨adjusted E,naturality E u⟩).property

theorem unit_unitary (j : J) : IsUnitaryIso (isoAt (unit E u) j) :=
  polarIso_unitary _ _ _ _

/-- Adjointification preserves unitarity at every vertex. -/
def upgrade : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (unit E u) (counit E)

theorem upgrade_unitary : IsUnitaryEquivalence (upgrade E u) where
  forward := u
  inverse := naturality E u
  unit := unit_unitary E u
  counit j := adjointify_unitary (unit_unitary E u j) (counit_unitary E j)

@[simp] theorem upgrade_hom : (upgrade E u).hom = E.hom := rfl

@[simp] theorem upgrade_inv_app (j : J) : (upgrade E u).inv.app j = E.inv.app j := rfl

end Inverse

/-- For a transformation with unitary naturality squares, pointwise
invertibility suffices to choose an inverse with unitary naturality and
pointwise unitary adjoint equivalence data. -/
theorem pointwise_iff {η : F ⟶ G} (u : unitaryNaturality F G η) :
    (∀ j, Bicategory.IsEquivalence (η.app j)) ↔
    ∃ E : Bicategory.Equivalence F G, E.hom = η ∧ IsUnitaryEquivalence E := by
  constructor
  · intro h
    obtain ⟨ψ,⟨i⟩,⟨j⟩⟩ := StrongTrans.isEquivalence_of_app η h
    let E : Bicategory.Equivalence F G := .mkOfAdjointifyCounit i j
    exact ⟨Inverse.upgrade E u,rfl,Inverse.upgrade_unitary E u⟩
  · rintro ⟨E,rfl,_⟩ j
    exact (E.appEquivalence j).isEquivalence

end CatLib.TwoCategory.UnitaryTransformation
