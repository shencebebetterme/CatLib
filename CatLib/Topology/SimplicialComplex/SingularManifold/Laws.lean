/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Links, circles, singular 3-manifolds and orientations of abstract simplicial complexes: examples
and first properties.
-/
public import CatLib.Topology.SimplicialComplex.SingularManifold
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section
/-! # Links, singular 3-manifolds and orientations: first properties -/

/-! ### Links -/

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K L : PreAbstractSimplicialComplex V}
  {s t u : Finset V}

omit [DecidableEq V] in
/-- Membership in the image of a complex under a renaming of the vertices. -/
theorem mem_faces_map {K : PreAbstractSimplicialComplex V} {f : V → W} {t : Finset W} :
    t ∈ (K.map f).faces ↔ ∃ t' ∈ K.faces, t'.image f = t :=
  Iff.rfl

end PreAbstractSimplicialComplex

/-! ### Circles and pairs of points -/

/-! ### Singular 3-manifolds -/

/-! ### Orientations -/

/-! ### The Euler number -/
