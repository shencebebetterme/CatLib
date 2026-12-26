/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Category.Pivotal
public import Canon.Other.Proofs.Category.ScalarEnd

@[expose] public section
/-!
# Quantum dimensions as scalars
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasScalarEnd_o k (𝟙_ C)] [RightRigidCategory C] [PivotalCategory C]

/-- The dimension of an object of a pivotal category as a scalar: the element of `k` by which its
categorical dimension acts on the tensor unit.

-/
noncomputable def qdim (X : C) : k :=
  endScalar k (catDim X)

end Canon
