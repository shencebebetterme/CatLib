/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Multifusion 2-categories whose central endomorphisms are identified with a braided category.
-/
public import CatLib.TwoCategory.Classification.Multifusion

@[expose] public section
/-!
# Multifusion 2-categories with a given centre

## Main definitions

* `CatLib.HigherCategory.MultifusionClassification.Centred`: multifusion 2-categories whose central
  endomorphisms are identified with `E`, and their weak equivalences over `E`.
-/

universe v u

open CategoryTheory CatLib.TwoCategory

namespace CatLib.HigherCategory.MultifusionClassification

/-- Multifusion 2-categories whose central endomorphisms are identified with `E`. -/
structure Centred (k : Type u) [Field k] (E : Type v) [Category.{u} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] where
  /-- The linear Gray monoid with its central functor. -/
  toCentralCat : CentralCat.{u, u} k (Fin 1) E
  /-- It is multifusion. -/
  isMultifusion : toCentralCat.toGrayCat.IsMultifusion
  /-- The functor to the central endomorphisms is an equivalence. -/
  isEquivalence_lift : toCentralCat.central.lift.IsEquivalence

/-- The morphisms are the weak equivalences. -/
instance {k : Type u} [Field k] {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] : Category (Centred k E) where
  Hom X Y := {Φ : X.toCentralCat ⟶ Y.toCentralCat //
    LinearGrayCat.Functor.IsWeakEquivalence Φ.functor}
  id X := ⟨𝟙 X.toCentralCat, LinearGrayCat.Functor.isWeakEquivalence_id _⟩
  comp Φ Ψ := ⟨Φ.1 ≫ Ψ.1, Φ.2.comp Ψ.2⟩
  id_comp Φ := Subtype.ext (Category.id_comp Φ.1)
  comp_id Φ := Subtype.ext (Category.comp_id Φ.1)
  assoc Φ Ψ Θ := Subtype.ext (Category.assoc Φ.1 Ψ.1 Θ.1)

end CatLib.HigherCategory.MultifusionClassification
