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
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section
/-! # Links, singular 3-manifolds and orientations of simplicial complexes -/

namespace PreAbstractSimplicialComplex

variable {V : Type*}

/-- The vertices of a complex: the points `v` for which `{v}` is a face. -/
def vertices (K : PreAbstractSimplicialComplex V) : Set V :=
  {v | {v} ∈ K.faces}

/-- The link of a finite set `s` in a complex `K`: its faces are the faces `t` of `K` that do not
meet `s` and whose union with `s` is a face of `K`.  For a simplex `s` of `K` these are the
simplices of the star of `s` that are disjoint from `s`.

Convention: the source takes a simplex `s` of `K`; here `s` is any finite set: the link of a non-empty set that is no face of `K` has no faces, and the link of the empty set is `K`.

See more: barrett-westbury-pl-invariants p.16 -/
def link [DecidableEq V] (K : PreAbstractSimplicialComplex V) (s : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {t | t.Nonempty ∧ Disjoint t s ∧ t ∪ s ∈ K.faces}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1, fun u hut hu => ⟨hu, ht.2.1.mono_left hut, ?_⟩⟩
    exact (K.isRelLowerSet_faces ht.2.2).2 (Finset.union_subset_union_left hut)
      (hu.mono Finset.subset_union_left)

end PreAbstractSimplicialComplex
