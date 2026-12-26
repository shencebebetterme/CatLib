/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Topology.SimplicialComplex.SingularManifold
public import Mathlib.Data.Finset.Card

@[expose] public section
/-! # Bistellar flips of abstract simplicial complexes -/

namespace PreAbstractSimplicialComplex

variable {V : Type*}

/-- A nonempty subset of a face is a face. -/
theorem mem_of_subset {K : PreAbstractSimplicialComplex V} {f g : Finset V} (hf : f ∈ K)
    (hg : g ⊆ f) (hne : g.Nonempty) : g ∈ K :=
  (K.isRelLowerSet_faces hf).2 hg hne

variable [DecidableEq V]

end PreAbstractSimplicialComplex

/-! # Links in a flipped complex -/
