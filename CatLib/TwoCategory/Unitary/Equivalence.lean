/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:40:49 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.TwoCore
public import CatLib.CategoryTheory.Dagger.Iso
public import CatLib.CategoryTheory.Dagger.Polar.Functor
public import CatLib.CategoryTheory.Dagger.Polar.Inverse
public import CatLib.TwoCategory.StateSum.Unitary.Basic

/-! # Polar normalization of an adjoint equivalence

In a C*-bicategory the phases of the unit and counit again satisfy the
triangle identities. Both original 1-cells are retained. This construction
uses the polar decomposition on hom categories and its compatibility
with both whiskerings.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory CStarCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {B : Type*} [Bicategory B] {X Y Z : B}

namespace DaggerBicategory
variable [∀ X Y : B, DaggerCategory (X ⟶ Y)] [DaggerBicategory B]

theorem precomp_dagger (f : X ⟶ Y) (Z : B) :
    Unitary.PreservesDagger (precomp Z f) :=
  fun m => (left f m).symm

theorem postcomp_dagger (X : B) (g : Y ⟶ Z) :
    Unitary.PreservesDagger (postcomp X g) :=
  fun m => (right m g).symm

theorem whiskerLeft_unitary (f : X ⟶ Y) {g h : Y ⟶ Z} {e : g ≅ h}
    (u : IsUnitaryIso e) : IsUnitaryIso (whiskerLeftIso f e) :=
  (left f e.hom).trans (congrArg (fun a => f ◁ a) u)

theorem whiskerRight_unitary {f g : X ⟶ Y} {e : f ≅ g} (u : IsUnitaryIso e)
    (h : Y ⟶ Z) : IsUnitaryIso (whiskerRightIso e h) :=
  (right e.hom h).trans (congrArg (fun a => a ▷ h) u)

/-- In a dagger bicategory the adjointification of a pair of unitary
comparison isomorphisms has a unitary counit. -/
theorem adjointify_unitary {f : X ⟶ Y} {g : Y ⟶ X}
    {η : 𝟙 X ≅ f ≫ g} {ε : g ≫ f ≅ 𝟙 Y}
    (u : IsUnitaryIso η) (v : IsUnitaryIso ε) : IsUnitaryIso (adjointifyCounit η ε) := by
  have h : IsUnitaryIso (rightZigzagIso ε.symm η.symm) := by
    unfold IsUnitaryIso
    rw [rightZigzagIso_hom, rightZigzagIso_inv, reflect_right,
      IsUnitaryIso.dagger_hom u.symm, IsUnitaryIso.dagger_hom v.symm]
  exact (whiskerLeft_unitary g ((unitRight f).symm.trans (h.trans (unitLeft f)))).trans v

end DaggerBicategory

namespace CStarBicategory
open DaggerBicategory
variable [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear ℂ (X ⟶ Y)]
  [∀ X Y : B, CStarCategory (X ⟶ Y)] [CStarBicategory B]

theorem phase_whiskerLeft (f : X ⟶ Y) {g h : Y ⟶ Z} (e : g ≅ h) :
    phase (whiskerLeftIso f e) = whiskerLeftIso f (phase e) :=
  (map_phase (precomp_dagger f Z) e).symm

theorem phase_whiskerRight {f g : X ⟶ Y} (e : f ≅ g) (h : Y ⟶ Z) :
    phase (whiskerRightIso e h) = whiskerRightIso (phase e) h :=
  (map_phase (postcomp_dagger X h) e).symm

/-- The triangle for phases follows from a unitary composite in one hom category. -/
theorem phase_triangle (E : Bicategory.Equivalence X Y) :
    leftZigzagIso (phase E.unit) (phase E.counit) =
      λ_ E.hom ≪≫ (ρ_ E.hom).symm := by
  have zig (η : 𝟙 X ≅ E.hom ≫ E.inv) (ε : E.inv ≫ E.hom ≅ 𝟙 Y) :
      leftZigzagIso η ε = whiskerRightIso η E.hom ≪≫
        α_ E.hom E.inv E.hom ≪≫ whiskerLeftIso E.hom ε := by
    apply Iso.ext
    dsimp [leftZigzagIso,bicategoricalIsoComp]
    simp
  have t := E.left_triangle
  rw [zig] at t
  have h := phase_comp_of_unitary (whiskerRightIso E.unit E.hom)
    (α_ E.hom E.inv E.hom ≪≫ whiskerLeftIso E.hom E.counit)
    (by rw [t]; exact (unitLeft E.hom).trans (unitRight E.hom).symm)
  have a : phase (α_ E.hom E.inv E.hom ≪≫ whiskerLeftIso E.hom E.counit) =
      α_ E.hom E.inv E.hom ≪≫ phase (whiskerLeftIso E.hom E.counit) :=
    Iso.ext (phase_pre _ (assoc E.hom E.inv E.hom) (whiskerLeftIso E.hom E.counit))
  rw [a, phase_whiskerRight,phase_whiskerLeft,t] at h
  exact (zig _ _).trans h

/-- Normalize the two comparison maps simultaneously, preserving both arrows. -/
def normalize (E : Bicategory.Equivalence X Y) : Bicategory.Equivalence X Y where
  hom := E.hom
  inv := E.inv
  unit := phase E.unit
  counit := phase E.counit
  left_triangle := phase_triangle E

theorem normalize_unit (E : Bicategory.Equivalence X Y) :
    IsUnitaryIso (normalize E).unit := phase_unitary E.unit

theorem normalize_counit (E : Bicategory.Equivalence X Y) :
    IsUnitaryIso (normalize E).counit := phase_unitary E.counit

/-- Normalization fixes precisely the equivalences with unitary comparisons. -/
theorem normalize_eq_iff (E : Bicategory.Equivalence X Y) :
    normalize E = E ↔ IsUnitaryIso E.unit ∧ IsUnitaryIso E.counit := by
  constructor
  · intro h
    exact h ▸ (show IsUnitaryIso (normalize E).unit ∧ IsUnitaryIso (normalize E).counit from
      ⟨normalize_unit E,normalize_counit E⟩)
  · rintro ⟨u,v⟩
    have hu : phase E.unit = E.unit := Iso.ext (phase_unit _ u)
    have hv : phase E.counit = E.counit := Iso.ext (phase_unit _ v)
    unfold normalize
    congr

@[simp] theorem normalize_normalize (E : Bicategory.Equivalence X Y) :
    normalize (normalize E) = normalize E :=
  (normalize_eq_iff _).mpr ⟨normalize_unit E,normalize_counit E⟩

end CStarBicategory
end CatLib.TwoCategory
