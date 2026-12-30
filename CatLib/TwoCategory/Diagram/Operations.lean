/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:30:35 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Operations on pseudonatural transformations

These constructions require only bicategories. They are shared by
restriction along a condensation generator, component replacement in
Gray monoids and postcomposition on diagrams.

Extracted from CatLib's Morita.Square, Morita.Restriction and
Gray.Braided.LoopUnit modules, copyright (c) 2026 Ce Shen.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

namespace Morita
open Pseudofunctor StrongTrans
universe w v u w' v' u'
variable {B : Type u} [Bicategory.{w,v} B] {D : Type u'} [Bicategory.{w',v'} D]
    {F H : B ⥤ᵖ D} {η θ : F ⟶ H} {X Y : B}

/-- The modification square at `f` for given endpoint 2-cells. -/
def Square (f : X ⟶ Y) (x : η.app X ⟶ θ.app X) (y : η.app Y ⟶ θ.app Y) : Prop :=
  F.map f ◁ y ≫ (θ.naturality f).hom = (η.naturality f).hom ≫ x ▷ H.map f

variable {A : Type*} [Bicategory A] (T : A ⥤ᵖ B)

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

end Morita

namespace Gray.Loop
variable {B : Type*} [Bicategory B]
variable {D : Type*} [Bicategory D] {F H : D ⥤ᵖ B}
    (t : Pseudofunctor.StrongTrans F H)
    (u : ∀ X : D, F.obj X ⟶ H.obj X) (i : ∀ X : D, t.app X ≅ u X)

set_option maxHeartbeats 1000000 in
/-- Replace the components of a strong transformation along isomorphisms.
The square at `f` is conjugated by `F(f) ◁ i(Y)⁻¹` and `i(X) ▷ H(f)`. -/
def replace : Pseudofunctor.StrongTrans F H where
  app := u
  naturality {X Y} f := whiskerLeftIso (F.map f) (i Y).symm ≪≫ t.naturality f ≪≫
    whiskerRightIso (i X) (H.map f)
  naturality_naturality {X Y f g} η := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← whisker_exchange_assoc, t.naturality_naturality_assoc, whisker_exchange]
  naturality_id X := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← whisker_exchange (i X).hom, t.naturality_id_assoc,
      whisker_exchange_assoc (F.mapId X).hom]
    simp
  naturality_comp {X Y Z} f g := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← whisker_exchange (i X).hom, t.naturality_comp_assoc,
      whisker_exchange_assoc (F.mapComp f g).hom]
    calc
      _ = (F.mapComp f g).hom ▷ u Z ⊗≫ F.map f ◁ F.map g ◁ (i Z).inv ⊗≫
          F.map f ◁ (t.naturality g).hom ⊗≫ F.map f ◁ ((i Y).hom ≫ (i Y).inv) ▷ H.map g ⊗≫
          (t.naturality f).hom ▷ H.map g ⊗≫ (i X).hom ▷ H.map f ▷ H.map g ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
      _ = _ := by bicategory

open scoped Pseudofunctor.StrongTrans

/-- The replacement is isomorphic to the initial transformation by
a modification with components `i(X)`. -/
def replaceIso : Iso (C := F ⟶ H) t (replace t u i) :=
  Pseudofunctor.StrongTrans.isoMk (η := t) (θ := replace t u i) i fun {X Y} f => by
    change F.map f ◁ (i Y).hom ≫ F.map f ◁ (i Y).inv ≫ (t.naturality f).hom ≫
      (i X).hom ▷ H.map f = _
    rw [whiskerLeft_hom_inv_assoc]

end Gray.Loop
end CatLib.TwoCategory
