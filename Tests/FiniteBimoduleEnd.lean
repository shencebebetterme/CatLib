/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:55:00 +08:00
-/
import CatLib.TensorCategory.Module.FiniteBimoduleEnd

open CatLib CategoryTheory MonoidalCategory Limits
attribute [local instance] DualModuleCategory.abelian RelativeCenter.imageLeftDual
  RelativeCenter.imageRightDual

universe v
variable {k : Type*} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{v,v} k C D)

example : FiniteAbelianCategory k M.endCat := M.finiteEnd
example : MonoidalLinear k M.endCat := inferInstance
example (X : M.endCat) :
    PreservesFiniteColimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorRight X) :=
  M.endTensor_rightExact X

#print axioms CatLib.FiniteBimoduleCategory.finiteEnd
#print axioms CatLib.FiniteBimoduleCategory.endTensor_rightExact
