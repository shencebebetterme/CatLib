/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:41:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.DualFork

/-! # The left and right integral equations and their transposes -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

variable (T) {X Y : C}
def IsRight {X Y : C} (f : T.obj X ⟶ Y) :=
  (coaction T X).f ≫ f ▷ T.obj (𝟙_ C) = f ≫ trivial T Y

def IsLeft {X Y : C} (f : T.obj X ⟶ Y) :=
  LeftModule.coact T ((LeftModule.free T).obj X) ≫ T.obj (𝟙_ C) ◁ f =
    f ≫ LeftModule.unitMap T Y

def Right {K : C ⥤ C} (v : T.toFunctor ⟶ K) := ∀ X, IsRight T (X := X) (v.app X)
def Left {K : C ⥤ C} (v : T.toFunctor ⟶ K) := ∀ X, IsLeft T (X := X) (v.app X)


theorem pre_right {Z : C} (f : X ⟶ Y) (u : T.obj Y ⟶ Z) (h : IsRight T u) :
    IsRight T (T.map f ≫ u) := by
  have w := ((RightModule.free T).map f).colinear
  have a : T.map f ≫ (coaction T Y).f = (coaction T X).f ≫ T.map f ▷ T.obj (𝟙_ C) :=
    congrArg T.forget.map w
  unfold IsRight at *
  rw [comp_whiskerRight,← assoc,← a,assoc,h,assoc]

theorem pre_left {Z : C} (f : X ⟶ Y) (u : T.obj Y ⟶ Z) (h : IsLeft T u) :
    IsLeft T (T.map f ≫ u) :=
  @pre_right C _ (tensorReversal C) T (cop T) X Y Z f u h

def regularR (X : C) : T.obj X ⟶ T.obj X ⊗ T.obj (𝟙_ C) := (coaction T X).f
def regularL (X : C) : T.obj X ⟶ T.obj (𝟙_ C) ⊗ T.obj X :=
  LeftModule.coact T ((LeftModule.free T).obj X)

variable [RigidCategory C]

def leftOn (X : C) : (T.obj X)ᘁ ⟶ T.obj (𝟙_ C) ⊗ (T.obj X)ᘁ :=
  toLeft ((T.obj X)ᘁ) (regularR T X)

def rightOn (X : C) : (ᘁ(T.obj X)) ⟶ (ᘁ(T.obj X)) ⊗ T.obj (𝟙_ C) :=
  toRight (ᘁ(T.obj X)) (regularL T X)

theorem test_right (f : T.obj X ⟶ Y) :
    IsRight T f ↔ (fᘁ) ≫ leftOn T X = (fᘁ) ≫ LeftModule.unitMap T ((T.obj X)ᘁ) := by
  have s : Slide (regularR T X) (leftOn T X) :=
    slide_left (Y := (T.obj X)ᘁ) _
  have t : Slide (trivial T Y) (LeftModule.unitMap T (Yᘁ)) :=
    Slide.one.post (T.η.app (𝟙_ C))
  have h := s.colinear t (coevaluation_comp_rightAdjointMate f).symm
  have w : (fᘁ) ≫ LeftModule.unitMap T ((T.obj X)ᘁ) =
      LeftModule.unitMap T (Yᘁ) ≫ T.obj (𝟙_ C) ◁ (fᘁ) :=
    @trivial_natural C _ (tensorReversal C) T _ _ (fᘁ)
  rw [w]
  exact eq_comm.trans h

theorem test_left (f : T.obj X ⟶ Y) :
    IsLeft T f ↔ (ᘁf) ≫ rightOn T X = (ᘁf) ≫ trivial T (ᘁ(T.obj X)) := by
  have s : Slide (rightOn T X) (regularL T X) :=
    slide_right (X := ᘁ(T.obj X)) _
  have t : Slide (trivial T (ᘁY)) (LeftModule.unitMap T Y) :=
    Slide.one.post (T.η.app (𝟙_ C))
  have h := t.colinear s (coevaluation_comp_leftAdjointMate f)
  rw [trivial_natural]
  exact eq_comm.trans h.symm

end CatLib.Bimonad.Integral
