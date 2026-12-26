/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Simple

@[expose] public section
/-! # Fermions and super vector spaces -/

open CategoryTheory MonoidalCategory Limits

namespace CatLib.FusionCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]

/-- A fermion: a self-dual invertible simple object `f`, so `f ⊗ f ≅ 𝟙`, whose braiding with
itself is minus the identity, as that of the odd line of super vector spaces.

-/
structure IsFermion (f : C) : Prop where
  /-- A fermion is simple. -/
  simple : Simple f
  /-- A fermion is its own inverse. -/
  tensor_self : Nonempty (f ⊗ f ≅ 𝟙_ C)
  /-- A fermion braids with itself by a sign. -/
  braiding_self : (β_ f f).hom = -𝟙 (f ⊗ f)

variable (C)

/-- The Müger centre is the category of super vector spaces: it contains a fermion `f`, and every
transparent simple object is isomorphic to the unit or to `f`. It is the form taken here of
*slightly degenerate*; a braided equivalence with super vector spaces is not part of it.

-/
def HasSuperVectorMuegerCentre : Prop :=
  ∃ f : C, IsFermion f ∧ mugerCenter C f ∧
    ∀ X : C, Simple X → mugerCenter C X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f)

end CatLib.FusionCategory
