/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Trivial actions of a monoidal category, and the discrete monoidal category of a monoid with
morphisms in a chosen universe.
-/
public import Mathlib.Algebra.Group.Defs
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.Basic

@[expose] public section
/-! # Trivial actions and discrete monoidal categories -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe v u v' u'

section trivialAction

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] (D : Type u') [Category.{v'} D]

/-- The trivial right action of a monoidal category `C` on a category `D`: `d ⊙ᵣ c = d` for
every object `c`, every morphism of `C` acts as an identity, and the associator and unitor
of the action are identities. -/
@[reducible]
def trivialRightAction : MonoidalRightAction C D where
  actionObj d _ := d
  actionHomLeft f _ := f
  actionHomRight d _ _ _ := 𝟙 d
  actionHom f _ := f
  actionAssocIso d _ _ := Iso.refl d
  actionUnitIso d := Iso.refl d

end trivialAction

namespace DiscreteIn

variable {G : Type u}

section empty

variable [IsEmpty G]

end empty

end DiscreteIn

end CatLib.TensorCategory
