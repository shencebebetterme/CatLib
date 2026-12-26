/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import CatLib.Topology.Barycentric
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section
/-! # Finite triangulations of topological spaces -/

open Set

namespace CatLib.FusionCategory

variable {V : Type*} [Fintype V]

/-- The closed simplex spanned by a set `s` of vertices inside the standard simplex on `V`: the
points whose barycentric coordinates are non-negative, add up to one and vanish outside `s`. -/
def closedSimplex (s : Finset V) : Set (V → ℝ) :=
  {x ∈ CatLib.barycentricSimplex V | ∀ v ∉ s, x v = 0}

/-- The standard geometric realisation of a finite simplicial complex with vertex set `V`: the
union in `V → ℝ` of the simplices that its faces span on the coordinate unit vectors.

-/
def geometricRealization (K : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  ⋃ s ∈ K.faces, closedSimplex s

end CatLib.FusionCategory
