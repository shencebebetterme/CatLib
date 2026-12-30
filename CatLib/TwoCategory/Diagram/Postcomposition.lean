/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:27:52 +08:00
-/
module

public import CatLib.TwoCategory.Diagram.Modifications

/-! # Postcomposition on the bicategory of diagrams

Postcomposition acts on strong transformations by inserting the target
compositors and on modifications by the action on 2-cells. The unit and
composition comparisons are the original comparisons at each vertex.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Diagram
open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {A B J : Type*} [Bicategory A] [Bicategory B] [Bicategory J]
  (F : A ⥤ᵖ B) {T U V : J ⥤ᵖ A}

/-- The comparison for the identity pseudonatural transformation. -/
def postId (T : J ⥤ᵖ A) :
    (onHom F T T).obj (𝟙 T) ≅ 𝟙 (T.comp F) :=
  StrongTrans.isoMk (fun i => F.mapId (T.obj i)) fun {i j} f => by
    change F.map (T.map f) ◁ (F.mapId _).hom ≫
        (ρ_ (F.map (T.map f))).hom ≫ (λ_ _).inv =
      ((F.mapComp _ _).inv ≫ F.map₂ ((ρ_ (T.map f)).hom ≫ (λ_ _).inv) ≫
        (F.mapComp _ _).hom) ≫ (F.mapId _).hom ▷ F.map (T.map f)
    rw [F.whiskerLeft_mapId_hom, F.whiskerRight_mapId_hom]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id_assoc,
      ← PrelaxFunctor.map₂_comp_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The comparison for vertical composition. -/
def postComp (η : T ⟶ U) (θ : U ⟶ V) :
    (onHom F T V).obj (η ≫ θ) ≅ (onHom F T U).obj η ≫ (onHom F U V).obj θ :=
  StrongTrans.isoMk (fun i => F.mapComp (η.app i) (θ.app i)) fun {i j} f => by
    change _ = _ ≫ (F.mapComp (η.app i) (θ.app i)).hom ▷ F.map (V.map f)
    simp [onHom,mapStrongTrans,Whitehead.map₂_associator_inv']
    rfl

/-- Change the target of all diagrams, transformations and modifications at once. -/
def post (J : Type*) [Bicategory J] : (J ⥤ᵖ A) ⥤ᵖ (J ⥤ᵖ B) where
  obj T := T.comp F
  map η := mapStrongTrans F η
  map₂ m := mapModification F m
  map₂_id {T U} η := (onHom F T U).map_id η
  map₂_comp {T U} _ _ _ a b := (onHom F T U).map_comp a b
  mapId T := postId F T
  mapComp η θ := postComp F η θ
  map₂_whisker_left η _ _ m := StrongTrans.homCategory.ext (fun i =>
    F.map₂_whisker_left (η.app i) (m.as.app i))
  map₂_whisker_right m θ := StrongTrans.homCategory.ext (fun i =>
    F.map₂_whisker_right (m.as.app i) (θ.app i))
  map₂_associator η θ ι := StrongTrans.homCategory.ext (fun i =>
    F.map₂_associator (η.app i) (θ.app i) (ι.app i))
  map₂_left_unitor η := StrongTrans.homCategory.ext (fun i =>
    F.map₂_left_unitor (η.app i))
  map₂_right_unitor η := StrongTrans.homCategory.ext (fun i =>
    F.map₂_right_unitor (η.app i))

@[simp] theorem post_obj (T : J ⥤ᵖ A) : (post F J).obj T = T.comp F := rfl

theorem post_mapFunctor (T U : J ⥤ᵖ A) :
    (post F J).mapFunctor T U = onHom F T U := rfl

end CatLib.TwoCategory.Diagram
