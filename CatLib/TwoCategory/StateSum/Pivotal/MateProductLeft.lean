/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:56:11 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.MateProduct

/-! # Naturality in the first strand of an object-mate product -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

namespace Mate
open Bicategory.Prod
variable {B : Type*} [Bicategory B] [Strict B] {X Y D E : B} (G : MonoidStructure B)

theorem square_left (q : E ⟶ D) :
    post ((sectL B E).toPseudofunctor.mapFunctor X Y) (show (Y,E) ⟶ (Y,D) from (𝟙 Y,q)) =
      pre (show (X,E) ⟶ (X,D) from (𝟙 X,q)) ((sectL B D).toPseudofunctor.mapFunctor X Y) := by
  refine CategoryTheory.Functor.ext (fun a => Prod.ext
    ((Category.comp_id a).trans (Category.id_comp a).symm)
    ((Category.id_comp q).trans (Category.comp_id q).symm)) ?_
  intro a b t
  apply Prod.ext
  · simp [post, pre, Strict.leftUnitor_eqToIso]
    change t ▷ 𝟙 Y = eqToHom (Category.comp_id a) ≫ t ≫ eqToHom (Category.comp_id b).symm
    simp [Strict.rightUnitor_eqToIso]
  · simp [post, pre]
    change 𝟙 (𝟙 E) ▷ q = eqToHom ((Category.id_comp q).trans (Category.comp_id q).symm) ≫
      q ◁ 𝟙 (𝟙 D) ≫ eqToHom ((Category.comp_id q).trans (Category.id_comp q).symm)
    simp

/-- Move a variable left strand past the fixed right strand `q`. -/
def exchangeLeft (X Y : B) (q : E ⟶ D) :
    post ((rightTensor G E).mapFunctor X Y) (G.L Y q) ≅
      pre (G.L X q) ((rightTensor G D).mapFunctor X Y) :=
  (after G.tensor ((sectL B E).toPseudofunctor.mapFunctor X Y)
    (show (Y,E) ⟶ (Y,D) from (𝟙 Y,q))).symm ≪≫
    eqToIso (congrArg (act G.tensor) (square_left q)) ≪≫
    before G.tensor (show (X,E) ⟶ (X,D) from (𝟙 X,q))
      ((sectL B D).toPseudofunctor.mapFunctor X Y)

theorem exchangeLeft_app (q : E ⟶ D) (f : X ⟶ Y) :
    (exchangeLeft G X Y q).app f = G.interchanger f q := by
  apply Iso.ext
  simp only [exchangeLeft, after, before, Iso.app_hom, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
    eqToIso.hom, eqToHom_app, MonoidStructure.interchanger]
  rfl

@[reassoc] theorem exchange_left (q : E ⟶ D) {f f' : X ⟶ Y} (u : f ⟶ f') :
    (rightTensor G E).map₂ u ▷ G.L Y q ≫ (G.interchanger f' q).hom =
      (G.interchanger f q).hom ≫ G.L X q ◁ (rightTensor G D).map₂ u := by
  rw [← exchangeLeft_app, ← exchangeLeft_app]
  exact (exchangeLeft G X Y q).hom.naturality u


end Mate

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {X A Y D Z E : B} (d : G.DualPair X A) (e : G.DualPair Y D) (j : G.DualPair Z E)
    {g : Y ⟶ Z} {q : E ⟶ D}

namespace ObjectMate

/-- Naturality in the strand which passes through the crossing. -/
theorem slide_naturality (h : G.L Y q ≫ e.ev ≅ G.R g E ≫ j.ev)
    {f f' : X ⟶ Y} (u : f ⟶ f') :
    (rightTensor G E).map₂ (u ▷ g) ▷ j.ev ≫ (slide e j h f').hom =
      (slide e j h f).hom ≫ G.L X q ◁ ((rightTensor G D).map₂ u ▷ e.ev) := by
  simp only [slide, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Pseudofunctor.map₂_whisker_right, comp_whiskerRight, Category.assoc,
    inv_hom_whiskerRight_assoc]
  erw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← Category.assoc (_ ▷ G.L Y q ▷ e.ev), ← comp_whiskerRight,
    Mate.exchange_left, comp_whiskerRight_assoc (G.interchanger f q).hom,
    associator_naturality_middle]
  rfl

end ObjectMate

/-- A coupon on the first factor becomes a coupon on the last factor. -/
theorem objectMate_comp_left {f f' : X ⟶ Y} (u : f ⟶ f') (g : Y ⟶ Z) :
    (objectMate d j).map (u ▷ g) ≫ (objectMate_comp d e j f' g).hom =
      (objectMate_comp d e j f g).hom ≫ (objectMate e j).obj g ◁ (objectMate d e).map u := by
  let H := (objectMate_ev e j).app g
  let N := uncap_precomp d ((objectMate e j).obj g)
  change (uncap d E).map ((rightTensor G E).map₂ (u ▷ g) ▷ j.ev) ≫
    ((uncap d E).map (ObjectMate.slide e j H f').hom ≫ N.hom.app _) =
      ((uncap d E).map (ObjectMate.slide e j H f).hom ≫ N.hom.app _) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, ObjectMate.slide_naturality,
    Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg ((uncap d E).map (ObjectMate.slide e j H f).hom ≫ ·)
    (N.hom.naturality ((rightTensor G D).map₂ u ▷ e.ev))

end CatLib.TwoCategory.StateSum
