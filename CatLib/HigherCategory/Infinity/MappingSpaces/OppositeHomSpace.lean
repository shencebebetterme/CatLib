/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.AlgebraicTopology.Quasicategory.OpDuality
public import CatLib.HigherCategory.Infinity.Boundary
public import CatLib.HigherCategory.Infinity.MappingSpaces.Opposite
public import CatLib.HigherCategory.SimplicialSet.HomSpaceNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

@[expose] public section
/-! # The cylinder of a map into the mapping space of the opposite -/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open Limits Opposite

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

/-- The comparison of opposites of products is inverse to the one by the identity on simplices. -/
theorem inv_prodComparison_opFunctor (X Y : SSet.{u}) :
    inv (CartesianMonoidalCategory.prodComparison opFunctor X Y) = opTensor X Y :=
  IsIso.inv_eq_of_hom_inv_id (by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    rfl)

end InfinityCat
