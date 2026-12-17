/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:55:59 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.MateProduct
public import CatLib.TwoCategory.StateSum.Pivotal.MateWhiskerNaturality

/-! # Naturality of the object-mate compositor in the second factor

Changing the second strand first slides its coupon past the last cap.
The Gray interchange and the cup comparison then move that coupon
to the first factor of the reversed composite.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {X A Y D Z E : B} (d : G.DualPair X A) (e : G.DualPair Y D) (j : G.DualPair Z E)

namespace ObjectMate
open Mate

/-- Cap pasting as a natural isomorphism in `g : Y ⟶ Z`. -/
def slideRight (f : X ⟶ Y) :
    post (act (rightTensor G E) (pre f (𝟭 (Y ⟶ Z)))) j.ev ≅
      post (L G X (objectMate e j)) (G.R f D ≫ e.ev) :=
  Functor.isoWhiskerRight (before (rightTensor G E) f (𝟭 (Y ⟶ Z))) (postcomp _ j.ev) ≪≫
    eqToIso (post_pre (G.R f E) (act (rightTensor G E) (𝟭 (Y ⟶ Z))) j.ev) ≪≫
    Functor.isoWhiskerRight (objectMate_ev e j).symm (precomp _ (G.R f E)) ≪≫
    eqToIso (post_pre (G.R f E) (L G Y (objectMate e j)) e.ev).symm ≪≫
    Functor.isoWhiskerRight (exchange G f (objectMate e j)).symm (postcomp _ e.ev) ≪≫
    eqToIso (post_post (L G X (objectMate e j)) (G.R f D) e.ev)

theorem slideRight_app (f : X ⟶ Y) (g : Y ⟶ Z) :
    (slideRight e j f).hom.app g = (slide e j ((objectMate_ev e j).app g) f).hom := by
  have p := congrArg Iso.inv (exchange_app G f (objectMate e j) g)
  simp only [Iso.app_inv, Iso.symm_inv] at p
  simp only [slideRight, slide, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToIso.inv,
    eqToHom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Iso.symm_hom, p, whiskerLeftIso_hom, whiskerRightIso_hom, Strict.associator_eqToIso]
  rfl

end ObjectMate

/-- A coupon on the second strand becomes one on the first strand
after the order reversal `(f ≫ g)# ≅ g# ≫ f#`. -/
theorem objectMate_comp_right (f : X ⟶ Y) {g g' : Y ⟶ Z} (v : g ⟶ g') :
    (objectMate d j).map (f ◁ v) ≫ (objectMate_comp d e j f g').hom =
      (objectMate_comp d e j f g).hom ≫ (objectMate e j).map v ▷ (objectMate d e).obj f := by
  let H := ObjectMate.slideRight e j f
  let k := G.R f D ≫ e.ev
  let F := uncap d E
  let q := objectMate e j
  have h : ((rightTensor G E).map₂ (f ◁ v) ▷ j.ev) ≫ H.hom.app g' =
      H.hom.app g ≫ (leftTensor G X).map₂ (q.map v) ▷ k := H.hom.naturality v
  simp only [objectMate_comp, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    ← ObjectMate.slideRight_app]
  change F.map ((rightTensor G E).map₂ (f ◁ v) ▷ j.ev) ≫ F.map (H.hom.app g') ≫ _ =
    (F.map (H.hom.app g) ≫ _) ≫ _
  rw [← F.map_comp_assoc, h, F.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun z => F.map (H.hom.app g) ≫ z) (uncap_precomp_naturality d (q.map v) k)

end CatLib.TwoCategory.StateSum
