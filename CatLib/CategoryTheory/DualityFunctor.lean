/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.IteratedTrace
public import CatLib.TensorCategory.ExactPairing.Laws
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Preadditive.Opposite

@[expose] public section
/-! # The duality functor of a rigid monoidal category is a monoidal equivalence -/

namespace CategoryTheory

open Category MonoidalCategory MonoidalOpposite Opposite ExactPairing

universe w v u

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C]

/-- Taking the dual morphism is additive. -/
theorem rightAdjointMate_add {X Y : C} (f g : X ⟶ Y) : (f + g)ᘁ = fᘁ + gᘁ := by
  simp [rightAdjointMate, MonoidalPreadditive.whiskerLeft_add,
    MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

end Linear

end CategoryTheory
