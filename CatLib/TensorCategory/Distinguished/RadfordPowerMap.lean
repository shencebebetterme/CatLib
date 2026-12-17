/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:33:32 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordPowerCrossing

/-! # Applying a tensor functor to a twisted crossing

For the induction in EGNO 7.19.2 it suffices that the target functor have
a natural, associative tensorator. No choice of quasi-inverse is needed.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.Radford

variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The two coherence laws for the binary tensorator that are used below. -/
structure Coherent {H : C ⥤ C} (m : Tensorator H) : Prop where
  natural : ∀ {X X' Y Y'} (f : X ⟶ X') (g : Y ⟶ Y'),
    (H.map f ⊗ₘ H.map g) ≫ (m X' Y').hom = (m X Y).hom ≫ H.map (f ⊗ₘ g)
  assoc : ∀ X Y Z,
    (m X Y).hom ▷ H.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ H.map (α_ X Y Z).hom =
      (α_ (H.obj X) (H.obj Y) (H.obj Z)).hom ≫ H.obj X ◁ (m Y Z).hom ≫ (m X (Y ⊗ Z)).hom

variable {H : C ⥤ C} {m : Tensorator H}

attribute [reassoc] Coherent.assoc

namespace Coherent

@[reassoc] theorem right (h : Coherent m) {X X' : C} (f : X ⟶ X') (Z : C) :
    H.map f ▷ H.obj Z ≫ (m X' Z).hom = (m X Z).hom ≫ H.map (f ▷ Z) := by
  have eq := h.natural f (𝟙 Z)
  rw [H.map_id, tensorHom_id, tensorHom_id] at eq
  exact eq

@[reassoc] theorem left (h : Coherent m) (Z : C) {Y Y' : C} (g : Y ⟶ Y') :
    H.obj Z ◁ H.map g ≫ (m Z Y').hom = (m Z Y).hom ≫ H.map (Z ◁ g) := by
  have eq := h.natural (𝟙 Z) g
  rw [H.map_id, id_tensorHom, id_tensorHom] at eq
  exact eq

@[reassoc] theorem assocInv (h : Coherent m) (X Y Z : C) :
    H.obj X ◁ (m Y Z).hom ≫ (m X (Y ⊗ Z)).hom ≫ H.map (α_ X Y Z).inv =
      (α_ (H.obj X) (H.obj Y) (H.obj Z)).inv ≫ (m X Y).hom ▷ H.obj Z ≫
        (m (X ⊗ Y) Z).hom := by
  apply (cancel_epi (α_ (H.obj X) (H.obj Y) (H.obj Z)).hom).mp
  rw [Iso.hom_inv_id_assoc, ← h.assoc_assoc, ← H.map_comp, Iso.hom_inv_id, H.map_id,
    Category.comp_id]

/-- Applying H to a morphism written in tensor coordinates. -/
def onTensor (m : Tensorator H) {X Y X' Y' : C} (f : X ⊗ Y ≅ X' ⊗ Y') :
    H.obj X ⊗ H.obj Y ≅ H.obj X' ⊗ H.obj Y' :=
  m X Y ≪≫ H.mapIso f ≪≫ (m X' Y').symm

@[reassoc] theorem leftTriple (h : Coherent m) (Z : C) {X Y X' Y' : C}
    (f : X ⊗ Y ≅ X' ⊗ Y') :
    H.obj Z ◁ (m X Y).hom ≫ (m Z (X ⊗ Y)).hom ≫ H.map (Z ◁ f.hom) =
      H.obj Z ◁ (onTensor m f).hom ≫ H.obj Z ◁ (m X' Y').hom ≫ (m Z (X' ⊗ Y')).hom := by
  rw [← h.left]
  simp only [onTensor, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, whiskerLeft_comp,
    Category.assoc, ← whiskerLeft_comp_assoc _ (m X' Y').inv, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp]

@[reassoc] theorem rightTriple (h : Coherent m) (Z : C) {X Y X' Y' : C}
    (f : X ⊗ Y ≅ X' ⊗ Y') :
    (m X Y).hom ▷ H.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ H.map (f.hom ▷ Z) =
      (onTensor m f).hom ▷ H.obj Z ≫ (m X' Y').hom ▷ H.obj Z ≫ (m (X' ⊗ Y') Z).hom := by
  rw [← h.right]
  simp only [onTensor, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, comp_whiskerRight,
    Category.assoc, ← comp_whiskerRight_assoc (m X' Y').inv, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

end Coherent

namespace Crossing

variable {F G : C ⥤ C} {a : Tensorator F} {b : Tensorator G} {D : C}

/-- Apply the same tensor functor H to the two sides of a crossing and to
its fixed object. -/
def map (s : Crossing a b D) (h : Coherent m) :
    Crossing (composite a m) (composite b m) (H.obj D) where
  iso X := Coherent.onTensor m (s.iso X)
  natural {X Y} f := by
    apply (cancel_mono (m D (G.obj Y)).hom).mp
    simp only [Coherent.onTensor, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.comp_map, Category.assoc, Iso.inv_hom_id, Category.comp_id, h.right_assoc,
      h.left, Iso.inv_hom_id_assoc, ← H.map_comp, s.natural]
  tensor X Y := by
    apply (cancel_mono (m D (G.obj (X ⊗ Y))).hom).mp
    have endMap : (Coherent.onTensor m (s.iso (X ⊗ Y))).hom ≫
        (m D (G.obj (X ⊗ Y))).hom =
        (m (F.obj (X ⊗ Y)) D).hom ≫ H.map (s.iso (X ⊗ Y)).hom := by
      simp [Coherent.onTensor]
    dsimp only [composite, Iso.trans_hom, Functor.mapIso_hom, Functor.comp_obj]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, endMap, h.right_assoc,
      h.left, ← H.map_comp]
    rw [s.tensor]
    simp only [H.map_comp, h.assoc_assoc, h.leftTriple_assoc, h.assocInv_assoc,
      h.rightTriple_assoc]

end Crossing
end CatLib.Radford
