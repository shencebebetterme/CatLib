/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.WeakEquivalence
public import Mathlib.CategoryTheory.Comma.Over.Pullback

@[expose] public section
/-! # Sharp maps and universal weak equivalences -/

universe u

open CategoryTheory

namespace Published2.SharpMap

/-- A map `q : X ⟶ B` of simplicial sets is **sharp** if base change along `q` keeps weak homotopy
equivalences: for every map `w : A' ⟶ A` of simplicial sets over `B` that is a weak homotopy
equivalence, the map `A' ×_B X ⟶ A ×_B X` of fibre products is one too.

See more: standard textbooks -/
def IsSharp {X B : SSet.{u}} (q : X ⟶ B) : Prop :=
  ∀ ⦃A' A : Over B⦄ (w : A' ⟶ A), HigherCat.IsWeakEquivalence w.left →
    HigherCat.IsWeakEquivalence ((Over.pullback q).map w).left

end Published2.SharpMap
