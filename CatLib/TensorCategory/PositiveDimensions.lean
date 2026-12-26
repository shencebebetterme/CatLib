/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.Chosen
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Simple

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-!
# Pivotal categories with positive dimensions

Over the complex numbers a pivotal structure may give every simple object a positive real
dimension, as the canonical spherical structure of a pseudo-unitary fusion category does.
-/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C]

/-- All simple objects have positive real dimension: the dimension of each is a positive real
multiple of the identity of the unit object, as for the canonical spherical structure of a
pseudo-unitary fusion category.

-/
def HasPositiveDimensions : Prop :=
  ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ ChosenPivotal.dim X = (r : ℂ) • 𝟙 (𝟙_ C)

end CatLib.FusionCategory
