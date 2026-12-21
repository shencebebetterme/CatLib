/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:47:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleBaseChange
public import CatLib.TensorCategory.Module.RightModuleActionLinear
public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras

/-! # Dominance and exactness of restriction for internal right modules -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits Category
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : C} [MonObj A] [MonObj B]
    (f : B ⟶ A) [IsMonHom f]

def freeMap (X : C) :
    (rightModuleMonad B).free.obj X ⟶ (restrictScalars f).obj ((rightModuleMonad A).free.obj X) where
  f := X ◁ f
  h := by
    change (X ◁ f) ▷ B ≫ (X ⊗ A) ◁ f ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      ((α_ X B B).hom ≫ X ◁ μ[B]) ≫ X ◁ f
    rw [assoc,← whiskerLeft_comp,IsMonHom.mul_hom,whiskerLeft_comp,MonoidalCategory.tensorHom_def,
      whiskerLeft_comp,associator_naturality_right_assoc,associator_naturality_middle_assoc,assoc]

theorem restriction_dominant [RightRigidCategory C] [Mono f] :
    IsDominant (restrictScalars f) := by
  intro M
  refine ⟨(rightModuleMonad A).free.obj M.A,_,freeMap f M.A,
    (freeAdjunction B).counit.app M,?_,?_⟩
  · let := (tensorLeftAdjunction M.A M.Aᘁ).isRightAdjoint
    exact (rightModuleMonad B).forget.mono_of_mono_map ((tensorLeft M.A).map_mono f)
  · apply (rightModuleMonad B).forget.epi_of_epi_map
    exact epi_of_epi_fac ((freeAdjunction B).right_triangle_components M)

section
variable [Abelian C] [RigidCategory C] [MonoidalPreadditive C]
    (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

instance : (restrictScalars f).Additive where
  map_add := Monad.Algebra.Hom.ext rfl

instance : (restrictScalars f).Linear k where
  map_smul _ _ := Monad.Algebra.Hom.ext rfl

theorem restriction_exact :
    PreservesFiniteLimits (restrictScalars f) ∧ PreservesFiniteColimits (restrictScalars f) := by
  let U := (rightModuleMonad B).forget
  let : PreservesFiniteLimits (restrictScalars f ⋙ U) :=
    inferInstanceAs (PreservesFiniteLimits (rightModuleMonad A).forget)
  let : PreservesFiniteColimits (restrictScalars f ⋙ U) :=
    inferInstanceAs (PreservesFiniteColimits (rightModuleMonad A).forget)
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves _ U,
    preservesFiniteColimits_of_reflects_of_preserves _ U⟩

end
end CatLib.RightModules
