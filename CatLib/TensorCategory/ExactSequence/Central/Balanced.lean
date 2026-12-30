/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:43:25 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Modules
public import CatLib.TensorCategory.Deequivariantization.CentralFree
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Balancing the right adjoint tensorator -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace TensorFunctor
open MonoidalLeftAction
open scoped MonoidalLeftAction
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "e" => a.counit.app (𝟙_ D)
variable [RigidCategory C]
local notation "H" => unitInternalHom a
open scoped CentralMonObj
local notation "K" => modules a

theorem left_action (X : D) :
    ((CentralMonObj.crossing (A)).β (R.obj X)).hom ≫ ((K).obj X).a =
      productMap a (𝟙_ D) X ≫ R.map (λ_ X).hom := by
  rw [modules_act]
  exact left_action_of_counit a X _ (leftAct_counit a X)

theorem balanced (X Y : D) :
    ((K).obj X).a ▷ R.obj Y ≫ productMap a X Y =
      (α_ _ _ _).hom ≫ R.obj X ◁ (((CentralMonObj.crossing (A)).β (R.obj Y)).hom ≫
        ((K).obj Y).a) ≫ productMap a X Y := by
  exact balanced_of_left_action a X Y _ (left_action a Y)

end TensorFunctor
end CatLib
