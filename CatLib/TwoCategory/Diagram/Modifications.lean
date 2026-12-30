/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:24:34 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.Whitehead
public import CatLib.TwoCategory.Diagram.Operations
public import CatLib.TwoCategory.MapStrongTrans

/-! # Modifications under postcomposition

A locally fully faithful pseudofunctor detects modification squares and
induces fully faithful functors between transformation categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Diagram
open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {A B J : Type*} [Bicategory A] [Bicategory B] [Bicategory J]
  (F : A ⥤ᵖ B) {T U : J ⥤ᵖ A} {η θ : T ⟶ U}

/-- Compare the image of an arbitrary square to the square of the images. -/
theorem map_square_iff {i j : J} (f : i ⟶ j) (x : η.app i ⟶ θ.app i)
    (y : η.app j ⟶ θ.app j) :
    F.map₂ (T.map f ◁ y ≫ (θ.naturality f).hom) =
      F.map₂ ((η.naturality f).hom ≫ x ▷ U.map f) ↔
    Morita.Square (η := mapStrongTrans F η) (θ := mapStrongTrans F θ) f
      (F.map₂ x) (F.map₂ y) := by
  rw [← cancel_epi (F.mapComp (T.map f) (η.app j)).inv,
    ← cancel_mono (F.mapComp (θ.app i) (U.map f)).hom]
  simp [Morita.Square,mapStrongTrans]
  rfl

/-- Postcomposition on modifications acts at each component. -/
def mapModification (m : η ⟶ θ) :
    StrongTrans.Hom (mapStrongTrans F η) (mapStrongTrans F θ) where
  as := {
    app i := F.map₂ (m.as.app i)
    naturality f := (map_square_iff F f _ _).mp (congrArg F.map₂ (m.as.naturality f)) }

/-- Target change as a functor on pseudonatural transformations. -/
def onHom (T U : J ⥤ᵖ A) : (T ⟶ U) ⥤ (T.comp F ⟶ U.comp F) where
  obj := mapStrongTrans F
  map := mapModification F
  map_id η := StrongTrans.homCategory.ext (fun i => F.map₂_id (η.app i))
  map_comp a b := StrongTrans.homCategory.ext
    (fun i => F.map₂_comp (a.as.app i) (b.as.app i))

variable [∀ a b, (F.mapFunctor a b).Full] [∀ a b, (F.mapFunctor a b).Faithful]

/-- A modification of the images lifts uniquely. -/
def onHomFullyFaithful (T U : J ⥤ᵖ A) : (onHom F T U).FullyFaithful where
  preimage {η θ} m := by
    let p (i : J) : η.app i ⟶ θ.app i :=
      (F.mapFunctor (T.obj i) (U.obj i)).preimage (m.as.app i)
    have hp (i : J) : F.map₂ (p i) = m.as.app i :=
      (F.mapFunctor (T.obj i) (U.obj i)).map_preimage (X := η.app i) (Y := θ.app i) _
    refine ⟨⟨p,?_⟩⟩
    intro i j f
    apply (F.mapFunctor (T.obj i) (U.obj j)).map_injective
    apply (map_square_iff F f (p i) (p j)).mpr
    rw [hp,hp]
    exact m.as.naturality f
  preimage_map m := by
    apply StrongTrans.homCategory.ext
    intro i
    exact (F.mapFunctor _ _).preimage_map (m.as.app i)
  map_preimage {η θ} m := by
    apply StrongTrans.homCategory.ext
    intro i
    exact (F.mapFunctor (T.obj i) (U.obj i)).map_preimage
      (X := η.app i) (Y := θ.app i) (m.as.app i)

end CatLib.TwoCategory.Diagram
