/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.Cofinal
public import CatLib.HigherCategory.MonoWeakEquivalence

@[expose] public section
/-! # Simplicial subsets that are unions of components -/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A homotopy equivalence is a weak homotopy equivalence. -/
theorem IsHomotopyEquivalence.isWeakEquivalence {f : X ⟶ Y} (hf : IsHomotopyEquivalence f) :
    HigherCat.IsWeakEquivalence f := by
  obtain ⟨g, hH, hK⟩ := hf
  exact HigherCat.isWeakEquivalence_of_homotopyInverse f g (Quot.sound hH) (Quot.sound hK)

/-- A weak homotopy equivalence of Kan complexes is a homotopy equivalence. -/
theorem isHomotopyEquivalence_of_isWeakEquivalence [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : HigherCat.IsWeakEquivalence f) : IsHomotopyEquivalence f := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_homotopyInverse
  exact ⟨g, HigherCat.nonempty_homotopy_of_mk_eq h₁, HigherCat.nonempty_homotopy_of_mk_eq h₂⟩

end InfinityCat
