/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:51:40 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Linear
public import CatLib.CategoryTheory.Linear.ModuleObjects.Abelian


/-! # Exactness of the tensor product on bialgebra modules

The forgetful functor creates all available limits and colimits. For each
shape, preservation by tensoring the carrier is sufficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k : Type*} [CommRing k]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {H : Type*} [Ring H] [Bialgebra k H]
open Coalgebra

variable {J : Type*} [Category* J] (X : ModuleObjects k H C)

section
variable [HasColimitsOfShape J C]

scoped instance leftColimits [PreservesColimitsOfShape J (tensorLeft X.obj)] :
    PreservesColimitsOfShape J (tensorLeft X) := by
  have : PreservesColimitsOfShape J (tensorLeft X ⋙ forget k H C) :=
    preservesColimitsOfShape_of_natIso (forgetLeft X).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget k H C)

scoped instance rightColimits [PreservesColimitsOfShape J (tensorRight X.obj)] :
    PreservesColimitsOfShape J (tensorRight X) := by
  have : PreservesColimitsOfShape J (tensorRight X ⋙ forget k H C) :=
    preservesColimitsOfShape_of_natIso (forgetRight X).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget k H C)
end

section
variable [HasLimitsOfShape J C]

scoped instance leftLimits [PreservesLimitsOfShape J (tensorLeft X.obj)] :
    PreservesLimitsOfShape J (tensorLeft X) := by
  have : PreservesLimitsOfShape J (tensorLeft X ⋙ forget k H C) :=
    preservesLimitsOfShape_of_natIso (forgetLeft X).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget k H C)

scoped instance rightLimits [PreservesLimitsOfShape J (tensorRight X.obj)] :
    PreservesLimitsOfShape J (tensorRight X) := by
  have : PreservesLimitsOfShape J (tensorRight X ⋙ forget k H C) :=
    preservesLimitsOfShape_of_natIso (forgetRight X).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget k H C)
end

scoped instance leftFiniteColimits [HasFiniteColimits C]
    [PreservesFiniteColimits (tensorLeft X.obj)] : PreservesFiniteColimits (tensorLeft X) where
  preservesFiniteColimits _ := inferInstance

scoped instance rightFiniteColimits [HasFiniteColimits C]
    [PreservesFiniteColimits (tensorRight X.obj)] : PreservesFiniteColimits (tensorRight X) where
  preservesFiniteColimits _ := inferInstance

scoped instance leftFiniteLimits [HasFiniteLimits C]
    [PreservesFiniteLimits (tensorLeft X.obj)] : PreservesFiniteLimits (tensorLeft X) where
  preservesFiniteLimits _ := inferInstance

scoped instance rightFiniteLimits [HasFiniteLimits C]
    [PreservesFiniteLimits (tensorRight X.obj)] : PreservesFiniteLimits (tensorRight X) where
  preservesFiniteLimits _ := inferInstance

end CatLib.ModuleObjects.Diagonal
