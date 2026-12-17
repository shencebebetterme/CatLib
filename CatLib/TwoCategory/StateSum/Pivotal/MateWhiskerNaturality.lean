/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:53:02 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.MateWhisker
public import CatLib.TwoCategory.StateSum.Pivotal.ObjectMateSlide

/-! # Naturality of the bend comparison in the precomposing strand -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X A C D : B}

namespace Uncap

omit [Strict B] in
/-- A map of commuting squares induces a natural change in the composite. -/
theorem pasteSquare_change {U V W : B} (l : D ⟶ U) {j j' : U ⟶ V} {g g' : D ⟶ C}
    (m : C ⟶ V) (r : W ⟶ A) (s : l ≫ j ≅ g ≫ m) (s' : l ≫ j' ≅ g' ≫ m)
    (v : j ⟶ j') (u : g ⟶ g') (e : l ◁ v ≫ s'.hom = s.hom ≫ u ▷ m) (t : V ⟶ W) :
    l ◁ (v ▷ t ▷ r) ≫ (pasteSquare l j' g' m r s').hom.app t =
      (pasteSquare l j g m r s).hom.app t ≫ u ▷ (m ≫ t ≫ r) := by
  change l ◁ (v ▷ t ▷ r) ≫ l ◁ (α_ j' t r).hom ≫ (α_ l j' _).inv ≫ s'.hom ▷ _ ≫
    (α_ g' m _).hom = (l ◁ (α_ j t r).hom ≫ (α_ l j _).inv ≫ s.hom ▷ _ ≫
    (α_ g m _).hom) ≫ u ▷ (m ≫ t ≫ r)
  calc
    _ = l ◁ (α_ j t r).hom ≫ (α_ l j _).inv ≫ (l ◁ v ≫ s'.hom) ▷ _ ≫
        (α_ g' m _).hom := by bicategory
    _ = _ := by rw [e]; bicategory

end Uncap

open Mate

theorem Mate.L_inv_unit (G : MonoidStructure B) (F : (D ⟶ C) ⥤ (D ⟶ C)) :
    pre (eqToHom (G.left_obj D).symm) (L G G.unit F) =
    post F (eqToHom (G.left_obj C).symm) := by
  calc
    _ = post (pre (eqToHom (G.left_obj D).symm)
      (post (L G G.unit F) (eqToHom (G.left_obj C)))) (eqToHom (G.left_obj C).symm) := by
      rw [← post_pre, post_post, eqToHom_trans, eqToHom_refl, post_id]
    _ = _ := by rw [L_unit, pre_pre, eqToHom_trans, eqToHom_refl, pre_id]

/-- The natural isomorphism with components `uncapLeg_slide d g`. -/
def legComparison (d : G.DualPair X A) (D C : B) :
    pre (uncapLeg d D) (L G A (L G X (𝟭 (D ⟶ C)))) ≅
      post (𝟭 (D ⟶ C)) (uncapLeg d C) := by
  let F := 𝟭 (D ⟶ C)
  let e := (exchange G d.coev F).symm
  let l := eqToHom (G.left_obj D).symm
  let r := G.α A X C
  refine eqToIso ?_ ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight e (postcomp _ r)) (precomp _ l) ≪≫
      eqToIso ?_
  · change _ = pre l (post (pre (G.R d.coev D) (L G (G.obj A X) F)) r)
    unfold uncapLeg
    rw [← pre_pre, ← pre_pre, L_L, post_pre]
    rfl
  · change pre l (post (post (L G G.unit F) (G.R d.coev C)) r) = _
    rw [← post_pre, ← post_pre, Mate.L_inv_unit, post_post, post_post]

theorem legComparison_app (d : G.DualPair X A) (g : D ⟶ C) :
    (legComparison d D C).hom.app g = (uncapLeg_slide d g).hom := by
  have p := congrArg Iso.inv (exchange_app G d.coev (𝟭 (D ⟶ C)) g)
  simp only [Iso.app_inv, Iso.symm_inv, Functor.id_obj] at p
  simp only [legComparison, uncapLeg_slide, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Iso.symm_hom, p, whiskerLeftIso_hom, whiskerRightIso_hom]
  rfl

theorem uncapLeg_slide_naturality (d : G.DualPair X A) {j j' : D ⟶ C} (u : j ⟶ j') :
    uncapLeg d D ◁ (leftTensor G A).map₂ ((leftTensor G X).map₂ u) ≫
        (uncapLeg_slide d j').hom = (uncapLeg_slide d j).hom ≫ u ▷ uncapLeg d C := by
  rw [← legComparison_app, ← legComparison_app]
  exact (legComparison d D C).hom.naturality u

section
variable {j j' : D ⟶ C}

/-- The object bend comparison is natural also in the precomposing strand. -/
theorem uncap_precomp_naturality (d : G.DualPair X A) (u : j ⟶ j') (t : G.obj X C ⟶ G.unit) :
    (uncap d D).map (((leftTensor G X).map₂ u) ▷ t) ≫ (uncap_precomp d j').hom.app t =
      (uncap_precomp d j).hom.app t ≫ u ▷ (uncap d C).obj t := by
  let l := uncapLeg d D
  let m := uncapLeg d C
  let T := leftTensor G A
  let r := eqToHom (G.right_obj A)
  let v := (leftTensor G X).map₂ u
  let sq (g : D ⟶ C) := Uncap.pasteSquare l (G.L A (G.L X g)) g m r (uncapLeg_slide d g)
  change l ◁ (T.map₂ (v ▷ t) ▷ r) ≫
    (l ◁ ((T.mapComp ((leftTensor G X).map j') t).hom ▷ r) ≫ (sq j').hom.app (T.map t)) =
    (l ◁ ((T.mapComp ((leftTensor G X).map j) t).hom ▷ r) ≫ (sq j).hom.app (T.map t)) ≫ _
  have slide := Uncap.pasteSquare_change l m r (uncapLeg_slide d j)
    (uncapLeg_slide d j') (T.map₂ v) u (uncapLeg_slide_naturality d u) (T.map t)
  have e : T.map₂ (v ▷ t) ≫ (T.mapComp ((leftTensor G X).map j') t).hom =
      (T.mapComp ((leftTensor G X).map j) t).hom ≫ T.map₂ v ▷ T.map t := by
    rw [Pseudofunctor.map₂_whisker_right]
    simp
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, e, comp_whiskerRight,
    whiskerLeft_comp]
  simp only [Category.assoc]
  exact congrArg (fun z => l ◁ ((T.mapComp ((leftTensor G X).map j) t).hom ▷ r) ≫ z) slide

end
end CatLib.TwoCategory.StateSum
