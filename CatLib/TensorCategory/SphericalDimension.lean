/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.QuantumDimension
public import CatLib.TensorCategory.Ribbon.Balanced.Spherical
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
open CatLib
/-!
# The dimension of a spherical category

For a semisimple spherical category over any field the dimension is the sum of the squares of the
dimensions of the simple objects. Over an algebraically closed field it is the global dimension of
the underlying fusion category, so it does not depend on the spherical structure. Ribbon categories
are spherical, so the notion applies to them.
-/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasScalarEnd k (𝟙_ C)] [RightRigidCategory C] [PivotalStructure C]
  [Finite (SimpleClass C)]

/-- The dimension of a spherical category with finitely many classes of simple objects: the sum of
the squares of the dimensions of one simple object from each class.

-/
noncomputable def sphericalDim [TraceSpherical C] : k :=
  haveI := Fintype.ofFinite (SimpleClass C)
  ∑ s : SimpleClass C, qdim k s.rep ^ 2

end CatLib.FusionCategory
