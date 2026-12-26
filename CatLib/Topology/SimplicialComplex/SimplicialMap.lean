/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

@[expose] public section
/-! # Combinatorial maps and simplicial maps of complexes -/

namespace PreAbstractSimplicialComplex

variable {V W : Type*}

/-- The relation `r` orders the simplices of the complex `K`: on the vertices of every simplex
of `K` it is a strict total order.  The order of a simplex is then the restriction of `r`, and
the order of a face of a simplex is the restriction of the order of the simplex. -/
def IsVertexOrder (K : PreAbstractSimplicialComplex V) (r : V → V → Prop) : Prop :=
  ∀ σ ∈ K.faces, (∀ v ∈ σ, ¬ r v v) ∧
    (∀ u ∈ σ, ∀ v ∈ σ, ∀ w ∈ σ, r u v → r v w → r u w) ∧
    ∀ v ∈ σ, ∀ w ∈ σ, v ≠ w → r v w ∨ r w v

end PreAbstractSimplicialComplex
