/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:15:03 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.DaggerModuleEquivalence
public import CatLib.TensorCategory.Module.FullSubcategoryAction
public import CatLib.TensorCategory.Unitary.Action

/-! # Unitary left actions on dagger modules

The free-module section commutes with tensoring on the left. Hence
the action on all right modules restricts to the dagger modules, and
the comparison with all modules intertwines the action. This construction
does not use a braiding or commutativity of the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNormalizedQSystem
open CategoryTheory MonoidalCategory MonoidalLeftAction UnitaryMonoidalCategory
open Unitary.Modules DaggerCategory Limits Idempotents
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
    [UnitaryMonoidalCategory C] {A : C} [MonObj A] (h : IsNormalizedQSystem A)
local notation "DM" => h.daggerModule.FullSubcategory

theorem daggerModule_action (X : C) (M : RightModules A) (m : h.daggerModule M) :
    h.daggerModule (X ⊙ₗ M) := by
  change dagger ((α_ X M.A A).hom ≫ X ◁ M.a) =
    (rightModuleSeparation _ h.frobenius h.special).liftMap (RightModules.tensorModule A X M)
  rw [rightModuleSeparation_tensor,dagger_comp,dagger_whiskerLeft,
    show dagger (α_ X M.A A).hom = _ from associator_unitary _ _ _,m]

instance moduleAction : MonoidalLeftAction C DM :=
  fullSubcategoryAction _ h.daggerModule_action

instance daggerAction : DaggerAction C DM := by
  apply DaggerAction.of_actionHom
  · intro X Y M N f g
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    exact tensor_dagger f g.hom.f
  · intro X Y M
    exact ObjectProperty.hom_ext _ (Monad.Algebra.Hom.ext (associator_unitary X Y M.obj.A))
  · intro M
    exact ObjectProperty.hom_ext _ (Monad.Algebra.Hom.ext (leftUnitor_unitary M.obj.A))

/-- The comparison with algebraic modules has identity action constraints. -/
def inclusionModuleFunctor : ModuleFunctor C DM (RightModules A) :=
  fullSubcategoryModuleInclusion _ h.daggerModule_action

end

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [UnitaryMonoidalCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [IsIdempotentComplete C]
    {A : C} [MonObj A] (h : IsNormalizedQSystem A)

/-- The comparison is an equivalence of module categories. -/
def moduleEquivalence : ModuleEquivalence C h.daggerModule.FullSubcategory (RightModules A) where
  toModuleFunctor := h.inclusionModuleFunctor
  isEquivalence := h.daggerInclusionIsEquivalence

end CatLib.IsNormalizedQSystem
