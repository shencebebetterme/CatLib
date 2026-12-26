/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Other.Proofs.Category.Pivotal
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
/-! # Additive spherical categories -/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]

/-- A spherical category is non-degenerate if the trace pairing between the morphisms from `X` to
`Y` and those from `Y` to `X` has trivial kernel for all `X` and `Y`: only the zero morphism is
negligible.

-/
def IsNondegenerateSpherical : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsNegligible f → f = 0

end Canon
