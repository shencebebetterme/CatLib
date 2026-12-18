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

abbrev productMap (X Y : D) : R.obj X ⊗ R.obj Y ⟶ R.obj (X ⊗ Y) :=
  letI := a.rightAdjointLaxMonoidal
  μ R X Y

omit [RigidCategory C] in
@[reassoc] theorem productMap_counit (X Y : D) :
    F.map (productMap a X Y) ≫ a.counit.app (X ⊗ Y) =
      δ F (R.obj X) (R.obj Y) ≫ (a.counit.app X ⊗ₘ a.counit.app Y) :=
  (a.homEquiv _ _).symm_apply_apply _

theorem right_action (X : D) :
    ((K).obj X).a = productMap a X (𝟙_ D) ≫ R.map (ρ_ X).hom := by
  rw [modules_act]
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,act_counit,F.map_comp,assoc]
  erw [a.counit.naturality,productMap_counit_assoc]
  rfl

theorem left_action (X : D) :
    ((CentralMonObj.crossing (A)).β (R.obj X)).hom ≫ ((K).obj X).a =
      productMap a (𝟙_ D) X ≫ R.map (λ_ X).hom := by
  rw [modules_act]
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit]
  refine (leftAct_counit a X).trans ?_
  rw [F.map_comp,assoc]
  erw [a.counit.naturality,productMap_counit_assoc]
  rfl

theorem balanced (X Y : D) :
    ((K).obj X).a ▷ R.obj Y ≫ productMap a X Y =
      (α_ _ _ _).hom ≫ R.obj X ◁ (((CentralMonObj.crossing (A)).β (R.obj Y)).hom ≫
        ((K).obj Y).a) ≫ productMap a X Y := by
  rw [right_action,left_action,comp_whiskerRight,whiskerLeft_comp,assoc,assoc (R.obj X ◁ _)]
  let := a.rightAdjointLaxMonoidal
  unfold productMap
  erw [μ_natural_left,μ_natural_right,← Functor.LaxMonoidal.associativity_assoc,
    ← R.map_comp,triangle]

theorem productMap_action (X Y : D) :
    productMap a X Y ▷ A ≫ ((K).obj (X ⊗ Y)).a =
      (α_ _ _ _).hom ≫ R.obj X ◁ ((K).obj Y).a ≫ productMap a X Y := by
  rw [right_action,right_action,whiskerLeft_comp,assoc (R.obj X ◁ _)]
  let := a.rightAdjointLaxMonoidal
  unfold productMap
  erw [μ_natural_right,← Functor.LaxMonoidal.associativity_assoc,← R.map_comp,
    ← rightUnitor_tensor_hom]
  rfl

end TensorFunctor
end CatLib
