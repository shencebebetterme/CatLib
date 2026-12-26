/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.TensorCategory.Pivotal.Chosen
public import CatLib.TensorCategory.UnitScalar

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# Quantum dimensions as scalars
-/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasScalarEnd k (𝟙_ C)] [RightRigidCategory C] [PivotalStructure C]

/-- The dimension of an object of a pivotal category as a scalar: the element of `k` by which its
categorical dimension acts on the tensor unit.

-/
noncomputable def qdim (X : C) : k :=
  endScalar k (ChosenPivotal.dim X)

end CatLib.FusionCategory
