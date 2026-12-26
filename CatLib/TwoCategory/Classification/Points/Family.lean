/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Dominance
public import CatLib.TwoCategory.Classification.BaseChange.Source
public import CatLib.TwoCategory.Classification.Descent.Equivalence
public import CatLib.TwoCategory.Classification.Points.Cones

@[expose] public section
open CatLib
/-!
# Multifusion 2-categories with identified centres as families

## Main results

* `areEquivalent_family`: multifusion 2-categories whose Müger centre is identified with the target
  of a faithful dominant functor `E ⥤ F` are families over every free model of the fibre functors of
  `E`.
-/

universe u

open CategoryTheory MonoidalCategory CatLib.TwoCategory CatLib.TensorCategory

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E F : Type (u + 1)} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [AdmitsMultifusion k E]
  [Category.{u} F] [Preadditive F] [Linear k F] [MonoidalCategory F] [SymmetricCategory F]
  [AdmitsMultifusion k F] {π : E ⥤ F} [π.Braided] [π.Additive] [π.Linear k]

/-- **Multifusion 2-categories with identified centres** are families over a free model of the fibre
functors. -/
theorem areEquivalent_family (hπ : π.Faithful) (hπ' : DominantBySimpleSubobjects π) (P : FreeModel k E) :
    AreEquivalent (nerve (Identified (k := k) π)) (nerve (Family π P)) :=
  areEquivalent_of_cones hπ hπ' (isWeakEquivalence_sourceFunctor P)
    (isWeakEquivalence_targetFunctor P)

end CatLib.HigherCategory.MultifusionClassification
