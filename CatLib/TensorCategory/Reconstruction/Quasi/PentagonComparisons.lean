/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:26:19 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.AssociatorIso

/-! # Fourfold comparisons for the pentagon in EGNO 5.12.4

All four maps start from the same right-associated tensor product. The
first three combine a pair of neighboring fibers with the tensorator. The
last map separates off the last fiber to act on the first three.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)
    (W X Y Z : C)

/-- Combine the first two fibers. -/
def firstComparison :
    F.obj W ⊗ (F.obj X ⊗ (F.obj Y ⊗ F.obj Z)) ≅
      F.obj (W ⊗ X) ⊗ (F.obj Y ⊗ F.obj Z) :=
  (α_ (F.obj W) (F.obj X) (F.obj Y ⊗ F.obj Z)).symm ≪≫
    whiskerRightIso (J.tensorIso.app (W, X)) (F.obj Y ⊗ F.obj Z)

/-- Combine the middle two fibers. -/
def middleComparison :
    F.obj W ⊗ (F.obj X ⊗ (F.obj Y ⊗ F.obj Z)) ≅
      F.obj W ⊗ (F.obj (X ⊗ Y) ⊗ F.obj Z) :=
  whiskerLeftIso (F.obj W) ((α_ (F.obj X) (F.obj Y) (F.obj Z)).symm ≪≫
    whiskerRightIso (J.tensorIso.app (X, Y)) (F.obj Z))

/-- Combine the last two fibers. -/
def lastComparison :
    F.obj W ⊗ (F.obj X ⊗ (F.obj Y ⊗ F.obj Z)) ≅
      F.obj W ⊗ (F.obj X ⊗ F.obj (Y ⊗ Z)) :=
  whiskerLeftIso (F.obj W) (whiskerLeftIso (F.obj X) (J.tensorIso.app (Y, Z)))

/-- Reassociate so that the action on the first three fibers can be
tensored with the identity of the last. -/
def appendComparison :
    F.obj W ⊗ (F.obj X ⊗ (F.obj Y ⊗ F.obj Z)) ≅
      (F.obj W ⊗ (F.obj X ⊗ F.obj Y)) ⊗ F.obj Z :=
  whiskerLeftIso (F.obj W) (α_ (F.obj X) (F.obj Y) (F.obj Z)).symm ≪≫
    (α_ (F.obj W) (F.obj X ⊗ F.obj Y) (F.obj Z)).symm

end CatLib.FiberEnd
