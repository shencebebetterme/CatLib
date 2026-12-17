/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:51:10 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.ObjectMateBasic

/-! # Sliding cups and caps past a varying strand

Strict identities of functors on hom categories, and the natural
interchange for a fixed strand against a variable one.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Mate
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
open scoped CategoryTheory.Prod
variable {B : Type*} [Bicategory B] [Strict B]
    {C : Type*} [Category* C] {X Y Z W : B}

abbrev pre (u : X ⟶ Y) (F : C ⥤ (Y ⟶ Z)) := F ⋙ precomp _ u
abbrev post (F : C ⥤ (X ⟶ Y)) (v : Y ⟶ Z) := F ⋙ postcomp _ v
abbrev act {A : Type*} [Bicategory A] {U V : A} (T : A ⥤ᵖ B) (F : C ⥤ (U ⟶ V)) :=
  F ⋙ T.mapFunctor _ _

theorem pre_pre (u : X ⟶ Y) (v : Y ⟶ Z) (F : C ⥤ (Z ⟶ W)) :
    pre u (pre v F) = pre (u ≫ v) F := by
  symm
  refine CategoryTheory.Functor.ext (fun a => Category.assoc u v (F.obj a)) ?_
  intro a b t
  simp [Strict.associator_eqToIso]

theorem post_post (F : C ⥤ (X ⟶ Y)) (u : Y ⟶ Z) (v : Z ⟶ W) :
    post (post F u) v = post F (u ≫ v) := by
  refine CategoryTheory.Functor.ext (fun a => Category.assoc (F.obj a) u v) ?_
  intro a b t
  simp [Strict.associator_eqToIso]

theorem post_pre (u : X ⟶ Y) (F : C ⥤ (Y ⟶ Z)) (v : Z ⟶ W) :
    post (pre u F) v = pre u (post F v) := by
  refine CategoryTheory.Functor.ext (fun a => Category.assoc u (F.obj a) v) ?_
  intro a b t
  simp [Strict.associator_eqToIso]

theorem pre_id (F : C ⥤ (X ⟶ Y)) : pre (𝟙 X) F = F := by
  refine CategoryTheory.Functor.ext (fun a => Category.id_comp (F.obj a)) ?_
  intro a b t
  simp [Strict.leftUnitor_eqToIso]

theorem post_id (F : C ⥤ (X ⟶ Y)) : post F (𝟙 Y) = F := by
  refine CategoryTheory.Functor.ext (fun a => Category.comp_id (F.obj a)) ?_
  intro a b t
  simp [Strict.rightUnitor_eqToIso]

omit [Strict B] in
theorem act_pre (T : StrictPseudofunctor B B) (u : X ⟶ Y) (F : C ⥤ (Y ⟶ Z)) :
    act T.toPseudofunctor (pre u F) = pre (T.map u) (act T.toPseudofunctor F) := by
  refine CategoryTheory.Functor.ext (fun a => T.map_comp u (F.obj a)) ?_
  intro a b t
  simpa only [T.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] using!
    T.toPseudofunctor.map₂_whisker_left u (F.map t)

omit [Strict B] in
theorem act_post (T : StrictPseudofunctor B B) (F : C ⥤ (X ⟶ Y)) (v : Y ⟶ Z) :
    act T.toPseudofunctor (post F v) = post (act T.toPseudofunctor F) (T.map v) := by
  refine CategoryTheory.Functor.ext (fun a => T.map_comp (F.obj a) v) ?_
  intro a b t
  simpa only [T.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] using!
    T.toPseudofunctor.map₂_whisker_right (F.map t) v

theorem act_transport {A : Type*} [Bicategory A] {U V : A}
    {T R : A ⥤ᵖ B} (e : T = R) (F : C ⥤ (U ⟶ V)) :
    pre (eqToHom (congrArg (fun L : A ⥤ᵖ B => L.obj U) e)) (act R F) =
      post (act T F) (eqToHom (congrArg (fun L : A ⥤ᵖ B => L.obj V) e)) := by
  subst R
  rw [eqToHom_refl, eqToHom_refl, pre_id, post_id]

section
variable {A : Type*} [Bicategory A] {U V T : A} (H : A ⥤ᵖ B)

/-- Applying a pseudofunctor to a path with a fixed initial segment. -/
def before (u : U ⟶ V) (F : C ⥤ (V ⟶ T)) :
    act H (pre u F) ≅ pre (H.map u) (act H F) :=
  NatIso.ofComponents (fun a => H.mapComp u (F.obj a)) (by
    intro a b t
    change H.map₂ (u ◁ F.map t) ≫ _ = _ ≫ H.map u ◁ H.map₂ (F.map t)
    rw [H.map₂_whisker_left]
    simp)

/-- Applying a pseudofunctor to a path with a fixed final segment. -/
def after (F : C ⥤ (U ⟶ V)) (v : V ⟶ T) :
    act H (post F v) ≅ post (act H F) (H.map v) :=
  NatIso.ofComponents (fun a => H.mapComp (F.obj a) v) (by
    intro a b t
    change H.map₂ (F.map t ▷ v) ≫ _ = _ ≫ H.map₂ (F.map t) ▷ H.map v
    rw [H.map₂_whisker_right]
    simp)
end

variable (G : MonoidStructure B)
abbrev L (X : B) (F : C ⥤ (Y ⟶ Z)) := act (leftTensor G X) F

theorem L_pre (X : B) (u : Y ⟶ Z) (F : C ⥤ (Z ⟶ W)) :
    L G X (pre u F) = pre (G.L X u) (L G X F) := act_pre (G.tensoringLeft X) u F

theorem L_post (X : B) (F : C ⥤ (Y ⟶ Z)) (v : Z ⟶ W) :
    L G X (post F v) = post (L G X F) (G.L X v) := act_post (G.tensoringLeft X) F v

theorem L_unit (F : C ⥤ (Y ⟶ Z)) :
    post (L G G.unit F) (eqToHom (G.left_obj Z)) = pre (eqToHom (G.left_obj Y)) F :=
  (act_transport G.left F).symm

open Bicategory.Prod

theorem L_L (X A : B) (F : C ⥤ (Y ⟶ Z)) :
    pre (G.α X A Y) (L G X (L G A F)) = post (L G (G.obj X A) F) (G.α X A Z) := by
  let K := act (sectR (X,A) B).toPseudofunctor F
  refine (act_transport G.assoc K).trans ?_
  suffices p : act (tensorLeft G.tensor) K = L G (G.obj X A) F by rw [p]; rfl
  let S (t : G.obj X A ⟶ G.obj X A) : C ⥤ ((G.obj X A,Y) ⟶ (G.obj X A,Z)) :=
    { obj a := (t,F.obj a)
      map f := 𝟙 t ×ₘ F.map f
      map_id a := by rw [F.map_id]; rfl
      map_comp u v := by rw [F.map_comp]; apply Prod.ext <;> simp }
  have e : act (tensorLeft G.tensor) K = act G.tensor (S (G.map (𝟙 X) (𝟙 A))) := by
    refine CategoryTheory.Functor.ext (fun a => rfl) ?_
    intro a b t
    change G.tensor.map₂ (a := (G.obj X A,Y)) (b := (G.obj X A,Z))
        (G.tensor.map₂ (𝟙 (𝟙 (X,A))) ×ₘ F.map t) = _
    rw [G.tensor.map₂_id]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  rw [e, G.map_id_id]
  rfl

theorem square (u : X ⟶ W) (F : C ⥤ (Y ⟶ Z)) :
    post (act (sectR X B).toPseudofunctor F) (show (X,Z) ⟶ (W,Z) from (u,𝟙 Z)) =
      pre (show (X,Y) ⟶ (W,Y) from (u,𝟙 Y)) (act (sectR W B).toPseudofunctor F) := by
  refine CategoryTheory.Functor.ext (fun a => Prod.ext
    ((Category.id_comp u).trans (Category.comp_id u).symm)
    ((Category.comp_id (F.obj a)).trans (Category.id_comp (F.obj a)).symm)) ?_
  intro a b t
  apply Prod.ext
  · simp [post, pre, act]
    change 𝟙 (𝟙 X) ▷ u = eqToHom ((Category.id_comp u).trans (Category.comp_id u).symm) ≫
      u ◁ 𝟙 (𝟙 W) ≫ eqToHom ((Category.comp_id u).trans (Category.id_comp u).symm)
    simp
  · simp [post, pre, act, Strict.leftUnitor_eqToIso]
    change F.map t ▷ 𝟙 Z = eqToHom (Category.comp_id (F.obj a)) ≫ F.map t ≫
      eqToHom (Category.comp_id (F.obj b)).symm
    simp [Strict.rightUnitor_eqToIso]

/-- Natural interchange of a fixed left strand with the varying right strand. -/
def exchange (u : X ⟶ W) (F : C ⥤ (Y ⟶ Z)) :
    post (L G X F) (G.R u Z) ≅ pre (G.R u Y) (L G W F) :=
  (after G.tensor (act (sectR X B).toPseudofunctor F)
    (show (X,Z) ⟶ (W,Z) from (u,𝟙 Z))).symm ≪≫
    eqToIso (congrArg (act G.tensor) (square u F)) ≪≫
    before G.tensor (show (X,Y) ⟶ (W,Y) from (u,𝟙 Y)) (act (sectR W B).toPseudofunctor F)

theorem exchange_app (u : X ⟶ W) (F : C ⥤ (Y ⟶ Z)) (a : C) :
    (exchange G u F).app a = (G.interchanger u (F.obj a)).symm := by
  apply Iso.ext
  simp only [exchange, after, before, Iso.app_hom, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
    eqToIso.hom, eqToHom_app, MonoidStructure.interchanger, Iso.trans_inv, Iso.symm_inv,
    eqToIso.inv, Category.assoc]
  rfl

end CatLib.TwoCategory.StateSum.Mate
