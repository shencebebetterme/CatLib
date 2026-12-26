/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

@[expose] public section
/-! # Weak homotopy equivalences of simplicial sets -/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

universe u

namespace CatLib.FusionCategory

/-- A weak equivalence of simplicial sets: for every Kan complex `Z`, precomposition induces a
bijection from the connected components of the simplicial set of maps `Y ⟶ Z` to those of the
simplicial set of maps `X ⟶ Z`. These are the weak equivalences of the usual (Kan–Quillen)
model structure.

-/
def IsWeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ Z : SSet.{u}, SSet.KanComplex Z →
    Function.Bijective (SSet.mapπ₀ ((MonoidalClosed.pre f).app Z))

end CatLib.FusionCategory
