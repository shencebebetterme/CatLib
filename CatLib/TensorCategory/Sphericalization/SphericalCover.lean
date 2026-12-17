/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.SphericalLifts
public import Mathlib.CategoryTheory.Products.Basic

/-! # The category of normalized double-dual lifts

Fix a natural isomorphism from the identity to the double dual. A lift whose
square is the square of this isomorphism amounts to an involution of its
underlying object. A morphism of lifts is exactly an intertwiner of involutions.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The underlying category used in sphericalization for a given fourth-dual isomorphism. -/
structure SphericalCover (δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C) where
  obj : C
  lift : NormalizedLift obj (δ.app obj)

namespace SphericalCover
variable {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C}

instance : Category (SphericalCover δ) where
  Hom X Y := {f : X.obj ⟶ Y.obj // f ≫ Y.lift.1.hom = X.lift.1.hom ≫ (doubleDual C).map f}
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [Functor.map_comp, Category.assoc, g.2, ← Category.assoc, f.2, Category.assoc]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

@[simps] def forget (δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C) : SphericalCover δ ⥤ C where
  obj X := X.obj
  map f := f.1

instance : (forget δ).Faithful where
  map_injective := Subtype.ext

/-- An underlying isomorphism intertwining two lifts is an isomorphism of lifts. -/
def isoMk {X Y : SphericalCover δ} (e : X.obj ≅ Y.obj)
    (h : e.hom ≫ Y.lift.1.hom = X.lift.1.hom ≫ (doubleDual C).map e.hom) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc, ← Functor.map_comp]
    simp⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

variable (j : 𝟭 C ≅ doubleDual C)

/-- The natural fourth-duality isomorphism obtained by squaring a natural double-dual lift. -/
def fourthSquare : 𝟭 C ≅ doubleDual C ⋙ doubleDual C :=
  j ≪≫ (Functor.leftUnitor (doubleDual C)).symm ≪≫ Functor.isoWhiskerRight j (doubleDual C)

@[simp] theorem fourthSquare_hom (X : C) :
    (fourthSquare j).hom.app X = j.hom.app X ≫ (doubleDual C).map (j.hom.app X) := by
  simp [fourthSquare]

/-- The automorphism comparing a lift with the chosen natural lift. -/
def involution (X : SphericalCover (fourthSquare j)) : X.obj ⟶ X.obj := X.lift.1.hom ≫ j.inv.app X.obj

theorem involution_lift (X : SphericalCover (fourthSquare j)) :
    involution j X ≫ j.hom.app X.obj = X.lift.1.hom := by simp [involution]

theorem involution_sq (X : SphericalCover (fourthSquare j)) :
    involution j X ≫ involution j X = 𝟙 X.obj := by
  let t := involution j X
  let p := j.hom.app X.obj
  let F := doubleDual C
  have nat : t ≫ p = p ≫ F.map t := j.hom.naturality t
  have lift : t ≫ p = X.lift.1.hom := involution_lift j X
  have sq : X.lift.1.hom ≫ F.map X.lift.1.hom = p ≫ F.map p := X.lift.2.trans (fourthSquare_hom j _)
  have : IsIso p := inferInstanceAs (IsIso (j.hom.app _))
  apply (cancel_mono (p ≫ F.map p)).mp
  change (t ≫ t) ≫ p ≫ F.map p = _
  rw [Category.assoc, ← Category.assoc t p, nat, Category.assoc p, ← F.map_comp, lift, ← Category.assoc,
    lift, sq, Category.id_comp]

/-- Equivariant maps between two lifts are exactly the maps commuting with their involutions. -/
theorem hom_iff {X Y : SphericalCover (fourthSquare j)} (f : X.obj ⟶ Y.obj) :
    f ≫ Y.lift.1.hom = X.lift.1.hom ≫ (doubleDual C).map f ↔
      f ≫ involution j Y = involution j X ≫ f := by
  have hn : f ≫ j.hom.app Y.obj = j.hom.app X.obj ≫ (doubleDual C).map f := j.hom.naturality f
  rw [← cancel_mono (j.hom.app Y.obj)]
  rw [Category.assoc, involution_lift, Category.assoc, hn, ← Category.assoc, involution_lift]

/-- Each involution supplies a normalized double-dual lift. -/
def ofInvolution (X : C) (t : X ⟶ X) (ht : t ≫ t = 𝟙 X) : SphericalCover (fourthSquare j) where
  obj := X
  lift := by
    let u : X ≅ X := ⟨t, t, ht, ht⟩
    refine ⟨u ≪≫ j.app X, ?_⟩
    have nat : t ≫ j.hom.app X = j.hom.app X ≫ (doubleDual C).map t := j.hom.naturality t
    change (t ≫ j.hom.app X) ≫ (doubleDual C).map (t ≫ j.hom.app X) = _
    rw [Functor.map_comp, Category.assoc, ← reassoc_of% nat, ← Category.assoc t t, ht, Category.id_comp]
    exact (fourthSquare_hom j X).symm

@[simp] theorem ofInvolution_involution (X : C) (t : X ⟶ X) (ht : t ≫ t = 𝟙 X) :
    involution j (ofInvolution j X t ht) = t := by
  change (t ≫ j.hom.app X) ≫ j.inv.app X = t
  simp

end SphericalCover
end CatLib
