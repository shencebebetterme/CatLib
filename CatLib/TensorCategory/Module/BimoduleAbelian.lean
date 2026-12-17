/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:06:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleEquivalence
public import CatLib.TensorCategory.Module.BimodulePresentation
public import CatLib.TensorCategory.Module.ModuleFunctorLinear
public import CatLib.TensorCategory.Module.RightModuleActionLinear
public import Mathlib.CategoryTheory.Abelian.Transfer

/-! # Abelian structure on right exact module functors (EGNO 7.11.1) -/

@[expose] public section
noncomputable section
namespace CatLib.tensorByBimodule
open CategoryTheory MonoidalCategory Limits

/-- Transport the abelian structure on left `A`-actions in right `B`-modules
along the bimodule equivalence. Neither algebra needs to be separable. -/
@[instance_reducible] def functorCategoryAbelian (k : Type*) [Field k] {C : Type*}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (A B : Mon C) :
    Abelian (RightExactModuleFunctor C (RightModules A.X) (RightModules B.X) k) := by
  let e := (bimoduleEquivalence k A B).symm.trans (Bimodule.actionModuleEquivalence A B)
  letI : HasFiniteProducts (RightExactModuleFunctor C (RightModules A.X) (RightModules B.X) k) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

end CatLib.tensorByBimodule
