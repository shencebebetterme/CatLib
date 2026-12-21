/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:06:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Theorem

/-! # Antipodes take coinvariant generators to integrals -/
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

variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T)
variable {X Y : C}

omit [RigidCategory C] in
theorem extend_right (M : RightModule T) (i : X ⟶ M.obj.A)
    (h : i ≫ M.ρ.f = i ≫ trivial T M.obj.A) (g : M.obj.A ⟶ Y)
    (e : g ≫ trivial T Y = M.ρ.f ≫ g ▷ T.obj (𝟙_ C)) :
    IsRight T (T.map i ≫ M.obj.a ≫ g) := by
  let f := RightModule.induce i h
  have t : (T.map i ≫ M.obj.a) ≫ M.ρ.f =
      (coaction T X).f ≫ (T.map i ≫ M.obj.a) ▷ T.obj (𝟙_ C) :=
    congrArg T.forget.map f.colinear
  unfold IsRight
  rw [← assoc,comp_whiskerRight,← assoc,← t,assoc,← e]
  simp only [assoc]

theorem evalR (y : X ⟶ ᘁ(T.obj Y))
    (h : y ≫ rightOn T Y = y ≫ trivial T (ᘁ(T.obj Y))) :
    IsRight T (T.map y ≫ r.app Y) := by
  let _ : LeftRigidCategory T.Algebra :=
    { leftDual M := @HasLeftDual.mk _ _ _ M (Compatible.first M (r.compatible M))
        (@Compatible.lift C _ _ T _ (Compatible.first M (r.compatible M)) M
          (LeftRigidCategory.leftDual M.A).exact (r.compatible M)) }
  let M := transposeL ((LeftModule.free T).obj Y)
  have a : Slide (rightOn T Y) (regularL T Y) :=
    slide_right (X := ᘁ(T.obj Y)) _
  have b : Slide (trivial T (ᘁY)) (LeftModule.unitMap T Y) :=
    Slide.one.post (T.η.app (𝟙_ C))
  have e := (a.colinear b (coevaluation_comp_leftAdjointMate (T.η.app Y))).mpr
    (@coaction_unit C _ (tensorReversal C) T (cop T) Y)
  rw [← r.recover]
  exact extend_right M y h (ᘁ(T.η.app Y)) e

theorem evalL (x : Y ⟶ (T.obj X)ᘁ)
    (h : x ≫ leftOn T X = x ≫ LeftModule.unitMap T ((T.obj X)ᘁ)) :
    IsLeft T (T.map x ≫ l.app X) := by
  let _ : RightRigidCategory T.Algebra :=
    { rightDual M := @HasRightDual.mk _ _ _ M (Compatible.second M (l.compatible M))
        (@Compatible.lift C _ _ T _ M (Compatible.second M (l.compatible M))
          (RightRigidCategory.rightDual M.A).exact (l.compatible M)) }
  let M := transposeR ((RightModule.free T).obj X)
  have a : Slide (regularR T X) (leftOn T X) :=
    slide_left (Y := (T.obj X)ᘁ) _
  have b : Slide (trivial T X) (LeftModule.unitMap T (Xᘁ)) :=
    Slide.one.post (T.η.app (𝟙_ C))
  have e := (b.colinear a (coevaluation_comp_rightAdjointMate (T.η.app X)).symm).mp
    (coaction_unit T X)
  rw [← l.recover]
  exact @extend_right C _ (tensorReversal C) T (cop T) Y (Xᘁ) M x h ((T.η.app X)ᘁ) e

end CatLib.Bimonad.Integral
