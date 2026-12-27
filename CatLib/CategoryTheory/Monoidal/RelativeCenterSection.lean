/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:23:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterLinear
public import CatLib.CategoryTheory.Monoidal.HalfBraiding

/-! # Sections of the relative center from central inclusions

Given an ambient half-braiding on each object of a full tensor subcategory,
the opposite relative half-braidings form a full monoidal subcategory of the
relative center. Its forgetful functor is an equivalence if all the opposite
half-braidings exist.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
variable {C : Type*} [Category* C] [MonoidalCategory C] {P : ObjectProperty C} [P.IsMonoidal]
    (b : ∀ W : P.FullSubcategory, HalfBraiding W.obj)
local notation "R" => RelativeCenter P.ι

/-- The relative half-braiding is prescribed by the central inclusion. -/
def oppositeSection : ObjectProperty (R) := fun X =>
  ∀ W : P.FullSubcategory, (X.2.β W).hom = ((b W).β X.1).inv

instance : (oppositeSection b).IsMonoidal where
  prop_unit := by
    intro W
    change ((𝟙_ (Center C)).2.β W.obj).hom = ((b W).β (𝟙_ C)).inv
    rw [Center.tensorUnit_β]
    have i : (b W).β (𝟙_ C) = ρ_ _ ≪≫ (λ_ _).symm := Iso.ext (b W).β_unit_hom
    rw [i]
    rfl
  prop_tensor X Y h j W := by
    have i : (b W).β (X.1 ⊗ Y.1) =
        RelativeHalfBraiding.crossTests ((b W).β X.1) ((b W).β Y.1) :=
      Iso.ext ((b W).monoidal X.1 Y.1)
    change (RelativeHalfBraiding.crossProduct (X.2.β W) (Y.2.β W)).hom = ((b W).β (X.1 ⊗ Y.1)).inv
    simp only [i, RelativeHalfBraiding.crossProduct, RelativeHalfBraiding.crossTests,
      Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,whiskerLeftIso_hom,whiskerRightIso_hom,
      whiskerLeftIso_inv,whiskerRightIso_inv,h W,j W,Category.assoc]
    rfl

local notation "D" => ObjectProperty.FullSubcategory (oppositeSection b)

/-- The restriction of the forgetful functor detects all morphisms. -/
abbrev sectionForget : D ⥤ C := (oppositeSection b).ι ⋙ forget P.ι

/-- Every underlying arrow respects the canonical opposite half-braiding. -/
def sectionMap {X Y : D} (f : X.obj.1 ⟶ Y.obj.1) : X ⟶ Y := by
  refine (oppositeSection b).homMk ⟨f,?_⟩
  intro W
  rw [X.property W,Y.property W,Iso.comp_inv_eq,Category.assoc,Iso.eq_inv_comp]
  exact ((b W).naturality f).symm

instance : (sectionForget b).Full where
  map_surjective f := ⟨sectionMap b f,rfl⟩

/-- A natural, multiplicative family of central objects gives a section
of the forgetful functor on the whole ambient category. -/
def IsCentralInclusion : Prop :=
  (∀ {V W : P.FullSubcategory} (f : V ⟶ W) X,
    f.hom ▷ X ≫ ((b W).β X).hom = ((b V).β X).hom ≫ X ◁ f.hom) ∧
  ∀ V W X, ((b (V ⊗ W)).β X).hom =
    (RelativeHalfBraiding.crossProduct ((b V).β X) ((b W).β X)).hom

variable {b} (h : IsCentralInclusion b)
/-- The unique lift whose underlying object is precisely X. -/
def IsCentralInclusion.object (X : C) : D := by
  let s : RelativeHalfBraiding P.ι X := {
    β U := ((b U).β X).symm
    naturality := by
      intro V W f
      change X ◁ f.hom ≫ ((b W).β X).inv = ((b V).β X).inv ≫ f.hom ▷ X
      rw [Iso.comp_inv_eq,Category.assoc,Iso.eq_inv_comp]
      exact (h.1 f X).symm
    monoidal := by
      intro V W
      have e : (b (V ⊗ W)).β X =
          RelativeHalfBraiding.crossProduct ((b V).β X) ((b W).β X) := Iso.ext (h.2 V W X)
      change X ◁ 𝟙 _ ≫ ((b (V ⊗ W)).β X).inv = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ X
      simp only [e,whiskerLeft_id,id_whiskerRight,Category.id_comp,Category.comp_id,
        RelativeHalfBraiding.crossProduct,Iso.trans_inv,Iso.symm_inv,whiskerLeftIso_inv,
        whiskerRightIso_inv,Category.assoc]
      rfl }
  exact ⟨⟨X,s⟩,fun _ => rfl⟩

include h in
theorem IsCentralInclusion.isEquivalence : (sectionForget b).IsEquivalence := by
  have : (sectionForget b).EssSurj := ⟨fun X => ⟨h.object X,⟨Iso.refl _⟩⟩⟩
  exact {}

end CatLib.RelativeCenter
