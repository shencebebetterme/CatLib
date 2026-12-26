/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.HigherCat.KanEdge
public import Canon.Lemmas.HigherCat.PathHom
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

@[expose] public section
/-! # Loopings at base objects in the same path component -/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen Limits

namespace HigherCat

/-! ### Evaluation of paths -/

/-- The inclusion of the constant paths is a weak homotopy equivalence. -/
theorem isWeakEquivalence_pathSpace_const (K : SSet.{u}) :
    IsWeakEquivalence (pathSpace.const K) :=
  IsWeakEquivalence.of_comp_right (isWeakEquivalence_pathSpace_ev_zero K)
    (by rw [pathSpace.const_ev]; exact isWeakEquivalence_id K)

/-- Evaluation of paths at either end point is a weak homotopy equivalence. -/
theorem isWeakEquivalence_pathSpace_ev (K : SSet.{u}) (i : Fin 2) :
    IsWeakEquivalence (pathSpace.ev K i) :=
  IsWeakEquivalence.of_comp_left (isWeakEquivalence_pathSpace_const K)
    (by rw [pathSpace.const_ev]; exact isWeakEquivalence_id K)

/-- The path space of a Kan complex is a Kan complex. -/
theorem kanComplex_pathSpace (K : SSet.{u}) [SSet.KanComplex K] :
    SSet.KanComplex (pathSpace K) := by
  have : SSet.KanComplex (K ⊗ K) := kanComplex_tensor K K
  have : Fibration (lift (pathSpace.ev K 0) (pathSpace.ev K 1)) := fibration_lift_pathSpace_ev K
  exact isFibrant_of_fibration (lift (pathSpace.ev K 0) (pathSpace.ev K 1))

/-! ### Loopings of levelwise weak equivalences -/

/-! ### The diagram of paths -/

variable {N : ℕ}

end HigherCat
