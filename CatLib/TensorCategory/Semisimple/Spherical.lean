/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.Chosen
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Semisimple spherical categories -/

universe w v u

namespace CategoryTheory

open MonoidalCategory
open scoped TensorProduct

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

variable {J : Type*} (S : J → C)

end Linear

section Spherical

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

end Spherical

end CategoryTheory

namespace CatLib.ChosenPivotal
open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C]
  {J : Type*} (S : J → C)

/-- The sum of the squares of the dimensions of the members of a family `S` of objects.  For a
family that consists of one simple object from each isomorphism class of simple objects of an
additive spherical category this is the dimension `IsAdditiveSpherical.categoryDim` of the
category, and computations are made with such families.  A dimension that is not a unique
scalar multiple of the identity of the unit object counts as zero, and so does a sum with
infinitely many non-zero terms. -/
noncomputable def categoryDim : k :=
  ∑ᶠ j, scalarRightDim k (S j) ^ 2

end CatLib.ChosenPivotal
