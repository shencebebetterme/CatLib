/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:54:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitPresentation

/-! # The two strict 2-categories of monoidal categories

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
Proposition 3.13. The comparison of presentations is unchanged on the components
of every monoidal natural transformation.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitPresentation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v u
variable {s : UnitStyle} {X Y Z : UnitPresentation.{v,u} s}

/-- Kock 3.14. A transformation compatible with both structural maps. -/
structure Transformation (f g : X ⟶ Y) where
  t : f.f.F ⟶ g.f.F
  tensor (A B : X.base.C) : (f.f.p.μ A B).hom ≫ t.app (X.base.A.tensor A B) =
    Y.base.A.map (t.app A) (t.app B) ≫ (g.f.p.μ A B).hom
  unit : f.ε.hom ≫ t.app X.I = g.ε.hom

namespace Transformation

@[ext] theorem ext {f g : X ⟶ Y} {a b : Transformation f g} (h : a.t = b.t) :
    a = b := by cases a; cases b; congr

instance : Category (X ⟶ Y) where
  Hom := Transformation
  id f := {
    t := 𝟙 _
    tensor A B := by simp only [NatTrans.id_app, Y.base.A.map_id, Category.id_comp, Category.comp_id]
    unit := Category.comp_id _ }
  comp a b := {
    t := a.t ≫ b.t
    tensor A B := by
      rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc,
        a.tensor, Category.assoc, b.tensor, ← Category.assoc, Y.base.A.map_comp]
    unit := by rw [NatTrans.comp_app, ← Category.assoc, a.unit, b.unit] }
  id_comp _ := ext (Category.id_comp _)
  comp_id _ := ext (Category.comp_id _)
  assoc _ _ _ := ext (Category.assoc _ _ _)

/-- Precomposition of monoidal transformations. -/
def pre (f : X ⟶ Y) {g h : Y ⟶ Z} (a : g ⟶ h) : f ≫ g ⟶ f ≫ h where
  t := Functor.whiskerLeft f.f.F a.t
  tensor A B := by
    change ((g.f.p.μ _ _).hom ≫ g.f.F.map (f.f.p.μ A B).hom) ≫ a.t.app _ =
      Z.base.A.map (a.t.app _) (a.t.app _) ≫ (h.f.p.μ _ _).hom ≫ h.f.F.map (f.f.p.μ A B).hom
    rw [Category.assoc, a.t.naturality, ← Category.assoc, a.tensor, Category.assoc]
  unit := by
    change (g.ε.hom ≫ g.f.F.map f.ε.hom) ≫ a.t.app _ = h.ε.hom ≫ h.f.F.map f.ε.hom
    rw [Category.assoc, a.t.naturality, ← Category.assoc, a.unit]

/-- Postcomposition of monoidal transformations. -/
def post {f g : X ⟶ Y} (a : f ⟶ g) (h : Y ⟶ Z) : f ≫ h ⟶ g ≫ h where
  t := Functor.whiskerRight a.t h.f.F
  tensor A B := by
    change ((h.f.p.μ _ _).hom ≫ h.f.F.map (f.f.p.μ A B).hom) ≫ h.f.F.map (a.t.app _) =
      Z.base.A.map (h.f.F.map (a.t.app _)) (h.f.F.map (a.t.app _)) ≫
        (h.f.p.μ _ _).hom ≫ h.f.F.map (g.f.p.μ A B).hom
    rw [Category.assoc, ← h.f.F.map_comp, a.tensor, h.f.F.map_comp, h.f.p.natural_assoc]
  unit := by
    change (h.ε.hom ≫ h.f.F.map f.ε.hom) ≫ h.f.F.map (a.t.app _) = h.ε.hom ≫ h.f.F.map g.ε.hom
    rw [Category.assoc, ← h.f.F.map_comp, a.unit]

theorem id_app (f : X ⟶ Y) (A : X.base.C) : (𝟙 f : f ⟶ f).t.app A = 𝟙 _ := rfl
theorem comp_app {f g h : X ⟶ Y} (a : f ⟶ g) (b : g ⟶ h) (A : X.base.C) :
    (a ≫ b).t.app A = a.t.app A ≫ b.t.app A := rfl
theorem eqToHom_app {f g : X ⟶ Y} (h : f = g) (A : X.base.C) :
    (eqToHom h).t.app A = eqToHom (congrArg (fun k : X ⟶ Y => k.f.F.obj A) h) := by
  cases h
  rfl

theorem pre_app (f : X ⟶ Y) {g h : Y ⟶ Z} (a : g ⟶ h) (A : X.base.C) :
    (pre f a).t.app A = a.t.app (f.f.F.obj A) := rfl
theorem post_app {f g : X ⟶ Y} (a : f ⟶ g) (h : Y ⟶ Z) (A : X.base.C) :
    (post a h).t.app A = h.f.F.map (a.t.app A) := rfl

theorem obj_comp (f : X ⟶ Y) (g : Y ⟶ Z) (A : X.base.C) :
    (f ≫ g).f.F.obj A = g.f.F.obj (f.f.F.obj A) := rfl
theorem obj_id (A : X.base.C) : (𝟙 X : X ⟶ X).f.F.obj A = A := rfl

end Transformation

open Transformation

local macro "unit_ext" : tactic => `(tactic|
  (apply Transformation.ext
   apply NatTrans.ext
   funext A
   simp only [eqToIso.hom, eqToIso.inv, Transformation.id_app, Transformation.comp_app,
     Transformation.pre_app, Transformation.post_app, Transformation.eqToHom_app,
     Transformation.obj_comp, Transformation.obj_id, eqToHom_refl,
     Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp]))

/-- Both choices of unit give a bicategory with the usual whiskerings. -/
instance bicategory : Bicategory (UnitPresentation.{v,u} s) where
  toCategoryStruct := inferInstance
  homCategory _ _ := inferInstance
  whiskerLeft f _ _ a := pre f a
  whiskerRight a h := post a h
  associator f g h := eqToIso (Category.assoc f g h)
  leftUnitor f := eqToIso (Category.id_comp f)
  rightUnitor f := eqToIso (Category.comp_id f)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft a := by unit_ext
  comp_whiskerLeft f g _ _ a := by unit_ext
  id_whiskerRight f g := by unit_ext
  comp_whiskerRight a b i := by unit_ext
  whiskerRight_id a := by unit_ext; rfl
  whiskerRight_comp a g h := by unit_ext; rfl
  whisker_assoc f _ _ a g := by unit_ext
  whisker_exchange a b := by
    apply Transformation.ext
    apply NatTrans.ext
    funext A
    exact (b.t.naturality (a.t.app A)).symm
  pentagon f g h i := by unit_ext
  triangle f g := by unit_ext

instance : Bicategory.Strict (UnitPresentation.{v,u} s) where
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end CatLib.UnitPresentation
