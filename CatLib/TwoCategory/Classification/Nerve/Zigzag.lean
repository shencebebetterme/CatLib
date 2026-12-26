/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Functors that are inverse up to zigzags of natural transformations are weak equivalences of nerves.
-/
public import CatLib.HigherCategory.NerveEquivalence
public import Mathlib.CategoryTheory.IsConnected

@[expose] public section
/-!
# Zigzags of natural transformations and nerves

## Main results

* `CatLib.HigherCategory.MultifusionClassification.isWeakEquivalence_nerveMap_of_zigzag`: functors that
  are inverse up to zigzags of natural transformations are weak equivalences of nerves.
-/

universe v u

open CategoryTheory HigherCat

namespace CatLib.HigherCategory.MultifusionClassification

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- A zigzag of natural transformations gives homotopic maps of nerves. -/
theorem homotopyClass_nerveMap_eq_of_zigzag {F G : C ⥤ D} (h : Zigzag F G) :
    HomotopyClass.mk (nerveMap F) = HomotopyClass.mk (nerveMap G) := by
  induction h with
  | refl => rfl
  | tail _ h' ih =>
    refine ih.trans ?_
    rcases h' with ⟨⟨α⟩⟩ | ⟨⟨α⟩⟩
    · exact homotopyClass_nerveMap_eq α
    · exact (homotopyClass_nerveMap_eq α).symm

/-- Functors that are inverse up to zigzags of natural transformations are weak equivalences of
nerves. -/
theorem isWeakEquivalence_nerveMap_of_zigzag (F : C ⥤ D) (G : D ⥤ C) (h : Zigzag (F ⋙ G) (𝟭 C))
    (h' : Zigzag (G ⋙ F) (𝟭 D)) : IsWeakEquivalence (nerveMap F) :=
  isWeakEquivalence_of_homotopyInverse (nerveMap F) (nerveMap G)
    (homotopyClass_nerveMap_eq_of_zigzag h) (homotopyClass_nerveMap_eq_of_zigzag h')

end CatLib.HigherCategory.MultifusionClassification
