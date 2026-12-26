/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Discrete.Space
public import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.CategoryTheory.Types.Monomorphisms

@[expose] public section
/-! # Mapping spaces out of corepresentable diagrams, and restriction along monomorphisms -/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace CatLib.FusionCategory

/-- Anodyne extensions are monomorphisms. -/
theorem mono_of_anodyneExtensions {A B : SSet.{u}} {i : A ⟶ B} (hi : SSet.anodyneExtensions i) :
    Mono i := by
  suffices SSet.anodyneExtensions.{u} ≤ MorphismProperty.monomorphisms _ from this _ hi
  rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
  refine MorphismProperty.retracts_le_iff.2 ?_
  refine le_trans (MorphismProperty.transfiniteCompositionsOfShape_monotone ℕ ?_)
    (MorphismProperty.transfiniteCompositionsOfShape_le _ _)
  rw [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
  exact J_le_monomorphisms

end CatLib.FusionCategory
