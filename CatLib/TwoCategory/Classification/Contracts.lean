/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.IsConnected

@[expose] public section
/-!
# Categories that are contractible by natural transformations

## Main definitions

* `CatLib.HigherCategory.MultifusionClassification.Contracts`: categories that are contractible by natural
  transformations.
-/

open CategoryTheory

namespace CatLib.HigherCategory.MultifusionClassification

/-- A category is contractible by natural transformations if a zigzag of natural transformations
connects its identity functor with a constant functor. -/
def Contracts (R : Type*) [Category R] : Prop :=
  ∃ r : R, Zigzag (𝟭 R) ((Functor.const R).obj r)

end CatLib.HigherCategory.MultifusionClassification
