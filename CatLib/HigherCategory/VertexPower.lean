/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.HomotopyPullback.Laws
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section
/-! # Powers of a simplicial set by the vertices of a simplex -/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace HigherCat

variable (a : SimplexCategoryᵒᵖ) {K L A B : SSet.{u}}

variable {a}

/-! ### The projection of a homotopy fibre product along a weak homotopy equivalence -/

variable {X Y Z : SSet.{u}}

/-- If `g : Y ⟶ Z` is a weak homotopy equivalence of Kan complexes and `X` is a Kan complex,
the projection of the homotopy fibre product of `f : X ⟶ Z` and `g` to `X` is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (f : X ⟶ Z) {g : Y ⟶ Z}
    (hg : IsWeakEquivalence g) [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] :
    IsWeakEquivalence (hoPullback.fst f g) := by
  have h₁ := isWeakEquivalence_hoPullback_map_snd hg f (𝟙 Z)
  have h₂ : IsWeakEquivalence (hoPullback.fst f (𝟙 Z)) :=
    IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id f)
      (by rw [hoPullback.lift_fst]; exact isWeakEquivalence_id X)
  have h := h₁.comp h₂
  rw [hoPullback.map_fst, Category.comp_id] at h
  rwa [Category.comp_id] at h

end HigherCat
