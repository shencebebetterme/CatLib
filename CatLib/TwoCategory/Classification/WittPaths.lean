/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The paths of the Witt space are the Witt equivalences.
-/
public import CatLib.TwoCategory.Classification.Witt
public import CatLib.TwoCategory.Classification.Frames.GluedContexts
public import CatLib.HigherCategory.SimplicialSpaces.Effective

@[expose] public section
/-! # Paths in the Witt space -/

universe u

open CategoryTheory HigherCat CatLib.TwoCategory Limits MonoidalCategory Opposite CatLib.HigherCategory

namespace CatLib.HigherCategory.MultifusionClassification.Context

variable (k : Type u) [Field k]

/-- The Witt space is the realisation of the contexts. -/
def toWitt : FiniteSets.realisation (contextNerve k) ⟶ (witt k).X where
  app _ := ↾fun x => x
  naturality _ _ _ := rfl

theorem ofPoint_toWitt : FiniteSets.ofPoint (contextNerve k) ≫ toWitt k = (wittClass k).hom := by
  ext m x
  rfl

end CatLib.HigherCategory.MultifusionClassification.Context
