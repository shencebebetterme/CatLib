/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:00:43 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Forget
public import CatLib.TensorCategory.Module.RelativeDeligneAlgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Linearity and exactness of the braided action on left modules
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open BraidedCategory MonObj
namespace LeftActionModules.Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] {M N : LeftActionModules C B} {X Y Z : C}
variable (A B)
local notation "BM" => LeftActionModules C B
local notation "AM" => LeftActionModules C A
local notation "ABM" => LeftActionModules C (A ⊗ B)
local notation "U" => Monad.forget (leftActionMonad C B)
local notation "V" => Monad.forget (leftActionMonad (LeftActionModules C B) A)

attribute [scoped instance] action

section
variable [Abelian C] [MonoidalPreadditive C]

scoped instance additiveLeft : (actionLeft (LeftActionModules C B) A).Additive where
  map_add {_ _ f g} := Monad.Algebra.Hom.ext
    ((tensorLeft A).map_add (f := f.f) (g := g.f))

scoped instance additiveRight (M : LeftActionModules C B) : (actionRight C M).Additive where
  map_add {_ _ f g} := Monad.Algebra.Hom.ext
    ((tensorRight M.A).map_add (f := f) (g := g))

variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

scoped instance linearLeft : (actionLeft (LeftActionModules C B) A).Linear k where
  map_smul f r := Monad.Algebra.Hom.ext ((tensorLeft A).map_smul r f.f)

scoped instance linearRight (M : LeftActionModules C B) : (actionRight C M).Linear k where
  map_smul f r := Monad.Algebra.Hom.ext ((tensorRight M.A).map_smul r f)

end

variable [RigidCategory C] [Abelian C] [MonoidalPreadditive C]

scoped instance leftColimits :
    PreservesFiniteColimits (actionLeft (LeftActionModules C B) A) := by
  have : PreservesFiniteColimits (actionLeft (BM) A ⋙ U) :=
    inferInstanceAs (PreservesFiniteColimits ((U) ⋙ tensorLeft A))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (U)

scoped instance rightLimits (M : LeftActionModules C B) :
    PreservesFiniteLimits (actionRight C M) := by
  let := (tensorRightAdjunction (ᘁM.A) M.A).isRightAdjoint
  have : PreservesFiniteLimits (actionRight C M ⋙ U) :=
    inferInstanceAs (PreservesFiniteLimits (tensorRight M.A))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (U)

scoped instance rightColimits (M : LeftActionModules C B) :
    PreservesFiniteColimits (actionRight C M) := by
  have : PreservesFiniteColimits (actionRight C M ⋙ U) :=
    inferInstanceAs (PreservesFiniteColimits (tensorRight M.A))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (U)

end LeftActionModules.Braided

end CatLib
