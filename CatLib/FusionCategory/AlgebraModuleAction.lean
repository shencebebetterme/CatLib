/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:52:35 +08:00
-/
module

public import CatLib.TensorCategory.Module.RightModuleActionLinear
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # Linear and exact actions on internal right modules

The action is `X ⊙ M = X ⊗ M`. For every algebra `A` in a fusion category
its right module category is a linear module category. Separability of `A`
makes it exact since every `A`-module is projective.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

namespace RightModules
/-- The action `X ⊙ M = X ⊗ M` makes right modules over any algebra in
a fusion category into a linear module category. -/
instance linearModuleCategory (A : C) [MonObj A] : LinearModuleCategory C (RightModules A) k where
  additive_left _ := inferInstance
  linear_left _ := inferInstance
  linear_right _ := inferInstance
  rightExact_right _ := inferInstance
  leftExact_right M := by
    let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
    exact (exact_of_all_projective _).1

/-- For separable `A`, every translate `P ⊙ M` is projective in `C_A`. -/
theorem exactAction_of_separable (A : C) [MonObj A] (sep : IsSeparableAlgebraObject A) :
    IsExactModuleAction C (RightModules A) :=
  fun _ _ _ => projective_of_semisimple (semisimple_of_fusion k sep) _
end RightModules
end CatLib
