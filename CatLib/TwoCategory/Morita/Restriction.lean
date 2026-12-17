/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:56:22 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Density

/-! # Restriction of pseudofunctors and descent on modifications -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Morita
open CategoryTheory Bicategory Pseudofunctor StrongTrans
universe w v u w' v' u'
variable {B : Type u} [Bicategory.{w,v} B] {D : Type u'} [Bicategory.{w',v'} D]
    {F H : B ⥤ᵖ D} {η θ : F ⟶ H} {G X Y Z : B}
variable {A : Type*} [Bicategory A] (T : A ⥤ᵖ B)
set_option backward.isDefEq.respectTransparency false

/-- Precompose a strong transformation with a pseudofunctor. -/
def restrictTrans (η : F ⟶ H) : T.comp F ⟶ T.comp H where
  app a := η.app (T.obj a)
  naturality f := η.naturality (T.map f)
  naturality_naturality w := η.naturality_naturality (T.map₂ w)
  naturality_id a := by
    change (η.naturality (T.map (𝟙 a))).hom ≫ η.app _ ◁
      (H.map₂ (T.mapId a).hom ≫ (H.mapId _).hom) =
      (F.map₂ (T.mapId a).hom ≫ (F.mapId _).hom) ▷ η.app _ ≫ _ ≫ _
    rw [whiskerLeft_comp, ← η.naturality_naturality_assoc, η.naturality_id,
      comp_whiskerRight, Category.assoc]
  naturality_comp f g := by
    change (η.naturality (T.map (f ≫ g))).hom ≫ η.app _ ◁
      (H.map₂ (T.mapComp f g).hom ≫ (H.mapComp _ _).hom) =
      (F.map₂ (T.mapComp f g).hom ≫ (F.mapComp _ _).hom) ▷ η.app _ ≫ _ ≫ _
    rw [whiskerLeft_comp, ← η.naturality_naturality_assoc, η.naturality_comp,
      comp_whiskerRight, Category.assoc]
    rfl

/-- Precompose a modification. -/
def restrictCell (m : η ⟶ θ) : restrictTrans T η ⟶ restrictTrans T θ where
  as := { app a := m.as.app (T.obj a)
          naturality f := m.as.naturality (T.map f) }

set_option maxHeartbeats 650000 in
/-- Restriction on the actual bicategory with pseudonatural transformations
as arrows and modifications as 2-cells. -/
def restrict (D : Type*) [Bicategory D] : (B ⥤ᵖ D) ⥤ᵖ (A ⥤ᵖ D) where
  obj F := T.comp F
  map η := restrictTrans T η
  map₂ m := restrictCell T m
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left f _ _ m := by
    apply StrongTrans.homCategory.ext
    intro a
    simp [restrictCell, restrictTrans]
  map₂_whisker_right m f := by
    apply StrongTrans.homCategory.ext
    intro a
    simp [restrictCell, restrictTrans]
  map₂_associator f g i := by
    apply StrongTrans.homCategory.ext
    intro a
    simp [restrictCell, restrictTrans]
  map₂_left_unitor f := by
    apply StrongTrans.homCategory.ext
    intro a
    simp [restrictCell, restrictTrans]
  map₂_right_unitor f := by
    apply StrongTrans.homCategory.ext
    intro a
    simp [restrictCell, restrictTrans]

/-- Testing a modification square is invariant under isomorphic arrows. -/
theorem square_of_iso {f g : X ⟶ Y} {x : η.app X ⟶ θ.app X} {y : η.app Y ⟶ θ.app Y}
    (e : f ≅ g) (h : Square f x y) : Square g x y := by
  unfold Square at *
  apply (cancel_epi ((F.map₂Iso e).hom ▷ η.app Y)).mp
  change F.map₂ e.hom ▷ η.app Y ≫ _ = F.map₂ e.hom ▷ η.app Y ≫ _
  rw [← whisker_exchange_assoc, θ.naturality_naturality, η.naturality_naturality_assoc,
    whisker_exchange, ← Category.assoc, h, Category.assoc]

/-- Restriction to a one-object presentation is fully faithful on
modifications if its loops exhaust the loops at a condensation generator. -/
def restrictionFullyFaithful [Subsingleton A] (o : A)
    (h : ∀ X : B, Nonempty (Condensation (T.obj o) X))
    [(T.mapFunctor o o).EssSurj] (F H : B ⥤ᵖ D) :
    ((restrict T D).mapFunctor F H).FullyFaithful where
  preimage {η θ} t := by
    let m : restrictTrans T η ⟶ restrictTrans T θ := t
    refine extend (η := η) (θ := θ) h (m.as.app o) (fun a => ?_)
    let P := T.mapFunctor o o
    exact square_of_iso (P.objObjPreimageIso a) (m.as.naturality (P.objPreimage a))
  preimage_map {η θ} m := by
    apply StrongTrans.homCategory.ext
    intro X
    exact atRetract_eq (h X).some _ _ (m.as.naturality _)
  map_preimage {η θ} m := by
    apply StrongTrans.homCategory.ext
    intro a
    obtain rfl := Subsingleton.elim o a
    let P := T.mapFunctor o o
    exact extend_app h (η := η) (θ := θ) (m.as.app o)
      (fun a => square_of_iso (P.objObjPreimageIso a) (m.as.naturality (P.objPreimage a)))

end CatLib.TwoCategory.Morita
