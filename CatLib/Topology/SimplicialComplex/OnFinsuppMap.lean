/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Standard realisations under a change of the vertex type.
-/
public import CatLib.Topology.SimplicialComplex.OnFinsupp

@[expose] public section
/-! # Standard realisations under a map of the vertex type -/

open Set

namespace Geometry.SimplicialComplex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The abstract complex of the nonempty proper subsets of `Fin (n + 1)`: the boundary of the
`n`-simplex. -/
def properFaces (n : ℕ) : PreAbstractSimplicialComplex (Fin (n + 1)) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    rintro rfl
    exact hs.2 (Finset.univ_subset_iff.1 hts)

end Geometry.SimplicialComplex
