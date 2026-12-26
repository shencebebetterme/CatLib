/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.Chosen
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Additive spherical categories -/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe v u w

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C]

/-- The trace radical at a pair of objects. -/
def IsNegligible {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, ChosenPivotal.leftTrace (g ≫ f) = 0

/-- A spherical category is non-degenerate if the trace pairing between the morphisms from `X` to
`Y` and those from `Y` to `X` has trivial kernel for all `X` and `Y`: only the zero morphism is
negligible.

-/
def IsNondegenerateSpherical : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsNegligible C f → f = 0

end CatLib.FusionCategory
