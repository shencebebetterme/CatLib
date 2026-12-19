/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:12:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleBaseChange

/-! # Images of free modules and exterior multiplication -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxMonoidal Functor.Monoidal
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option maxRecDepth 4000
set_option maxHeartbeats 950000
universe u v l
set_option backward.isDefEq.respectTransparency false
variable {C B : Type*} [Category* C] [Category* B] [MonoidalCategory C] [MonoidalCategory B]
    (F : C ⥤ B) [F.Monoidal] (R : Mon C)

local notation "S" => F.mapMon.obj R
local notation "J" => laxImage F R

/-- The tensorator identifies the images of free modules. -/
def imageFree (Y : C) :
    (rightModuleMonad (S).X).free.obj (F.obj Y) ≅ (J).obj ((rightModuleMonad R.X).free.obj Y) :=
  Monad.Algebra.isoMk (μIso F Y R.X) (by
    change μ F Y R.X ▷ F.obj R.X ≫ μ F (Y ⊗ R.X) R.X ≫
        F.map ((α_ Y R.X R.X).hom ≫ Y ◁ MonObj.mul (X := R.X)) =
      ((α_ (F.obj Y) (F.obj R.X) (F.obj R.X)).hom ≫
        F.obj Y ◁ (μ F R.X R.X ≫ F.map (MonObj.mul (X := R.X)))) ≫ μ F Y R.X
    rw [Functor.map_comp,associativity_assoc,whiskerLeft_comp,Category.assoc,
      Category.assoc,μ_natural_right])

/-- Images also commute with the action of an object in the source. -/
def imageAction (Y : C) (x : RightModules R.X) :
    F.obj Y ⊙ₗ (J).obj x ≅ (J).obj (Y ⊙ₗ x) :=
  Monad.Algebra.isoMk (μIso F Y x.A) (by
    change μ F Y x.A ▷ F.obj R.X ≫ μ F (Y ⊗ x.A) R.X ≫
        F.map ((α_ Y x.A R.X).hom ≫ Y ◁ x.a) =
      ((α_ (F.obj Y) (F.obj x.A) (F.obj R.X)).hom ≫
        F.obj Y ◁ (μ F x.A R.X ≫ F.map x.a)) ≫ μ F Y x.A
    rw [Functor.map_comp,associativity_assoc,whiskerLeft_comp,Category.assoc,
      Category.assoc,μ_natural_right])

variable (X : B) (Y : C)

/-- Free modules commute with exterior multiplication. -/
def exteriorFree :
    (rightModuleMonad (S).X).free.obj (X ⊗ F.obj Y) ≅
      X ⊙ₗ (J).obj ((rightModuleMonad R.X).free.obj Y) :=
  (show _ ≅ X ⊙ₗ (rightModuleMonad (S).X).free.obj (F.obj Y) from
  Monad.Algebra.isoMk (α_ X (F.obj Y) (F.obj R.X)) (by
    change (α_ X (F.obj Y) (F.obj R.X)).hom ▷ F.obj R.X ≫
      (α_ X (F.obj Y ⊗ F.obj R.X) (F.obj R.X)).hom ≫
        X ◁ ((α_ (F.obj Y) (F.obj R.X) (F.obj R.X)).hom ≫ F.obj Y ◁ MonObj.mul (X := (S).X)) =
      ((α_ (X ⊗ F.obj Y) (F.obj R.X) (F.obj R.X)).hom ≫
        (X ⊗ F.obj Y) ◁ MonObj.mul (X := (S).X)) ≫ (α_ X (F.obj Y) (F.obj R.X)).hom
    erw [whiskerLeft_comp,pentagon_assoc,Category.assoc,associator_naturality_right])) ≪≫
    (actionLeft _ X).mapIso (imageFree F R Y)

/-- On the free generator the comparison is the exterior product of
the identity and the original universal arrow. -/
theorem exteriorFree_unit :
    (rightModuleMonad (S).X).η.app (X ⊗ F.obj Y) ≫ (exteriorFree F R X Y).hom.f =
      X ◁ F.map ((rightModuleMonad R.X).η.app Y) := by
  change ((ρ_ (X ⊗ F.obj Y)).inv ≫ (X ⊗ F.obj Y) ◁
    (ε F ≫ F.map (MonObj.one (X := R.X)))) ≫
      (α_ X (F.obj Y) (F.obj R.X)).hom ≫ (𝟙 X ⊗ₘ μ F Y R.X) =
    X ◁ F.map ((ρ_ Y).inv ≫ Y ◁ MonObj.one (X := R.X))
  rw [id_tensorHom,Category.assoc,associator_naturality_right_assoc,whiskerLeft_comp,
    whiskerLeft_comp,Category.assoc,← whiskerLeft_comp,← whiskerLeft_comp,
    μ_natural_right,Functor.map_comp]
  rw [rightUnitor_tensor_inv,Category.assoc,Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp,Functor.LaxMonoidal.right_unitality_inv_assoc]

end CatLib.RightModules
