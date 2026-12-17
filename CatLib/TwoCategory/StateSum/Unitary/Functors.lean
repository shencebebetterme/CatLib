/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:59:58 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Basic
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Dagger pseudofunctors, unitary transformations and modifications

Between transformations with unitary naturality constraints the adjoint
of a modification is again a modification. The entire category of such
transformations therefore carries the pointwise dagger.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod

namespace IsUnitaryIso
variable {C : Type*} [Category* C] [DaggerCategory C] {X Y Z : C}

theorem refl (X : C) : IsUnitaryIso (Iso.refl X) := DaggerCategory.dagger_id X

theorem trans {e : X ≅ Y} {d : Y ≅ Z} (he : IsUnitaryIso e) (hd : IsUnitaryIso d) :
    IsUnitaryIso (e ≪≫ d) := by
  change dagger (e.hom ≫ d.hom) = _
  rw [DaggerCategory.dagger_comp,he,hd]
  rfl

theorem transport (e : X = Y) : IsUnitaryIso (eqToIso e) := by
  subst e
  exact refl X

end IsUnitaryIso

namespace TwoCategory
variable {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D]
  [∀ X Y : B, DaggerCategory (X ⟶ Y)] [∀ X Y : C, DaggerCategory (X ⟶ Y)]
  [∀ X Y : D, DaggerCategory (X ⟶ Y)]

/-- Two-component reflection on the hom categories of a product bicategory. -/
instance productDagger (X Y : B × C) : DaggerCategory (X ⟶ Y) where
  dagger u := (dagger u.1,dagger u.2)
  dagger_id f := Prod.ext (DaggerCategory.dagger_id f.1) (DaggerCategory.dagger_id f.2)
  dagger_comp u v := Prod.ext (DaggerCategory.dagger_comp u.1 v.1)
    (DaggerCategory.dagger_comp u.2 v.2)
  dagger_dagger u := Prod.ext (DaggerCategory.dagger_dagger u.1)
    (DaggerCategory.dagger_dagger u.2)

instance productDaggerBicategory [DaggerBicategory B] [DaggerBicategory C] :
    DaggerBicategory (B × C) where
  left f _ _ v := Prod.ext (DaggerBicategory.left f.1 v.1) (DaggerBicategory.left f.2 v.2)
  right u p := Prod.ext (DaggerBicategory.right u.1 p.1) (DaggerBicategory.right u.2 p.2)
  assoc f g h := Prod.ext (DaggerBicategory.assoc f.1 g.1 h.1)
    (DaggerBicategory.assoc f.2 g.2 h.2)
  unitLeft f := Prod.ext (DaggerBicategory.unitLeft f.1) (DaggerBicategory.unitLeft f.2)
  unitRight f := Prod.ext (DaggerBicategory.unitRight f.1) (DaggerBicategory.unitRight f.2)

/-- Dagger compatibility of a pseudofunctor. In particular the composition
constraint is a unitary 2-cell, even when it is not an identity. -/
structure DaggerPseudofunctor (F : B ⥤ᵖ C) : Prop where
  map {X Y : B} {f g : X ⟶ Y} (u : f ⟶ g) : F.map₂ (dagger u) = dagger (F.map₂ u)
  unit (X : B) : IsUnitaryIso (F.mapId X)
  compIso {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) : IsUnitaryIso (F.mapComp f g)

namespace DaggerPseudofunctor

theorem identity (B : Type*) [Bicategory B] [∀ X Y : B, DaggerCategory (X ⟶ Y)] :
    DaggerPseudofunctor (Pseudofunctor.id B) where
  map _ := rfl
  unit _ := IsUnitaryIso.refl _
  compIso _ _ := IsUnitaryIso.refl _

variable {F : B ⥤ᵖ C} {G : C ⥤ᵖ D}

theorem preserves (h : DaggerPseudofunctor F) {X Y : B} {f g : X ⟶ Y}
    {e : f ≅ g} (u : IsUnitaryIso e) : IsUnitaryIso (F.map₂Iso e) := by
  change dagger (F.map₂ e.hom) = F.map₂ e.inv
  rw [← h.map,u]

theorem comp (h : DaggerPseudofunctor F) (k : DaggerPseudofunctor G) :
    DaggerPseudofunctor (F.comp G) where
  map u := (congrArg G.map₂ (h.map u)).trans (k.map _)
  unit X := (k.preserves (h.unit X)).trans (k.unit (F.obj X))
  compIso f g := (k.preserves (h.compIso f g)).trans (k.compIso (F.map f) (F.map g))

end DaggerPseudofunctor

open scoped Pseudofunctor.StrongTrans

/-- Transformations with unitary naturality comparisons. No condition is imposed
on the pointwise 1-cells. -/
def unitaryNaturality (F G : B ⥤ᵖ C) : ObjectProperty (F ⟶ G) :=
  fun η => ∀ ⦃X Y : B⦄ (f : X ⟶ Y), IsUnitaryIso (η.naturality f)

abbrev UnitaryTransformation (F G : B ⥤ᵖ C) := (unitaryNaturality F G).FullSubcategory

namespace UnitaryTransformation
variable [DaggerBicategory C] {F G : B ⥤ᵖ C} {η θ : UnitaryTransformation F G}

/-- The identity transformation has unitary comparison maps. -/
def identity (F : B ⥤ᵖ C) : UnitaryTransformation F F :=
  ⟨𝟙 F,fun _ _ f =>
    (DaggerBicategory.unitRight (F.map f)).trans (DaggerBicategory.unitLeft (F.map f)).symm⟩

/-- Vertical pasting of transformations preserves unitary naturality. -/
def comp {H : B ⥤ᵖ C} (η : UnitaryTransformation F G) (θ : UnitaryTransformation G H) :
    UnitaryTransformation F H := by
  refine ⟨η.obj ≫ θ.obj,?_⟩
  intro X Y f
  have r : IsUnitaryIso (Bicategory.whiskerRightIso (η.obj.naturality f) (θ.obj.app Y)) :=
    (DaggerBicategory.right _ _).trans (congrArg (fun m => m ▷ θ.obj.app Y) (η.property f))
  have l : IsUnitaryIso (Bicategory.whiskerLeftIso (η.obj.app X) (θ.obj.naturality f)) :=
    (DaggerBicategory.left _ _).trans (congrArg (fun m => η.obj.app X ◁ m) (θ.property f))
  exact (DaggerBicategory.assoc (F.map f) (η.obj.app Y) (θ.obj.app Y)).symm.trans
    (r.trans ((DaggerBicategory.assoc (η.obj.app X) (G.map f) (θ.obj.app Y)).trans
      (l.trans (DaggerBicategory.assoc (η.obj.app X) (θ.obj.app X) (H.map f)).symm)))

/-- Reflect each box of a modification. The adjoint of its naturality square
commutes after cancelling the two unitary sides. -/
def adjoint (m : η ⟶ θ) : θ ⟶ η := ObjectProperty.homMk {
  as := {
    app := fun X => dagger (m.hom.as.app X)
    naturality := by
      intro X Y f
      have h := congrArg dagger (m.hom.as.naturality f)
      rw [DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,
        DaggerBicategory.left,DaggerBicategory.right,η.property f,θ.property f] at h
      simpa only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id]
        using (θ.obj.naturality f).hom ≫= h =≫ (η.obj.naturality f).hom } }

instance (F G : B ⥤ᵖ C) : DaggerCategory (UnitaryTransformation F G) where
  dagger := adjoint
  dagger_id η := ObjectProperty.hom_ext _ (Pseudofunctor.StrongTrans.homCategory.ext
    (fun X => DaggerCategory.dagger_id (η.obj.app X)))
  dagger_comp u v := ObjectProperty.hom_ext _ (Pseudofunctor.StrongTrans.homCategory.ext
    (fun X => DaggerCategory.dagger_comp (u.hom.as.app X) (v.hom.as.app X)))
  dagger_dagger u := ObjectProperty.hom_ext _ (Pseudofunctor.StrongTrans.homCategory.ext
    (fun X => DaggerCategory.dagger_dagger (u.hom.as.app X)))

omit [∀ X Y : B, DaggerCategory (X ⟶ Y)] in
@[simp] theorem dagger_app (m : η ⟶ θ) (X : B) :
    (dagger m).hom.as.app X = dagger (m.hom.as.app X) := rfl

end UnitaryTransformation
end TwoCategory
end CatLib
