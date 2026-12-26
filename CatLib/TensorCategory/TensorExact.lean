/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Families
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

@[expose] public section
open CatLib
/-!
# Exactness of tensor products

Tensoring with an object is exact when the category is semisimple, as short exact sequences
split, and when the category is rigid, as tensoring then has adjoints on both sides.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace CatLib.FusionCategory

variable {C : Type u} [Category.{v} C] [Abelian C]

section Semisimple

variable [HasSimpleBiproducts C]

variable [MonoidalCategory C] [MonoidalPreadditive C] (X : C)

instance : PreservesFiniteLimits (tensorLeft X) :=
  (HasSimpleBiproducts.exact _).1

instance : PreservesFiniteColimits (tensorLeft X) :=
  (HasSimpleBiproducts.exact _).2

instance : PreservesFiniteLimits (tensorRight X) :=
  (HasSimpleBiproducts.exact _).1

instance : PreservesFiniteColimits (tensorRight X) :=
  (HasSimpleBiproducts.exact _).2

end Semisimple

section Rigid

variable [MonoidalCategory C] [RigidCategory C] (X : C)

omit [Abelian C]

instance preservesFiniteLimits_tensorLeft_of_rigid : PreservesFiniteLimits (tensorLeft X) :=
  have := (tensorLeftAdjunction X (Xᘁ)).rightAdjoint_preservesLimits
  inferInstance

instance preservesFiniteColimits_tensorLeft_of_rigid : PreservesFiniteColimits (tensorLeft X) :=
  have := (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  inferInstance

instance preservesFiniteLimits_tensorRight_of_rigid : PreservesFiniteLimits (tensorRight X) :=
  have := (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits
  inferInstance

instance preservesFiniteColimits_tensorRight_of_rigid :
    PreservesFiniteColimits (tensorRight X) :=
  have := (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits
  inferInstance

end Rigid

end CatLib.FusionCategory
