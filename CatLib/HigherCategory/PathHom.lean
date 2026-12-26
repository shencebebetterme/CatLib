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
/-! # The homotopy fibre of the diagonal: the space of paths -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen Opposite

namespace HigherCat

variable {P Q X Y K : SSet.{u}}

/-! ### Paths in a product -/

/-! ### The path space and the mapping path space of the diagonal -/

/-- Evaluation of paths at their start is a weak homotopy equivalence: the constant paths give a
homotopy inverse. -/
theorem isWeakEquivalence_pathSpace_ev_zero (K : SSet.{u}) :
    IsWeakEquivalence (pathSpace.ev K 0) := by
  refine isWeakEquivalence_of_homotopyInverse _ (pathSpace.const K) ?_ ?_
  · refine HomotopyClass.mk_eq_of_homotopy
      { h := pathSpace.contraction K
        h₀ := pathSpace.ι₀_contraction K
        h₁ := pathSpace.ι₁_contraction K
        rel := ?_ }
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · rw [pathSpace.const_ev]

/-! ### Paths between two points and the homotopy fibre of the diagonal -/

/-! ### The points of the space of paths -/

/-! ### The arrows of a constant diagram -/

end HigherCat
