/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
public import CatLib.Topology.SimplicialComplex.SingularManifold
public import CatLib.Topology.PiecewiseLinear.Bistellar

@[expose] public section
/-! # Closed combinatorial manifolds and their moves -/

noncomputable section

universe u v

namespace PreAbstractSimplicialComplex

variable {V : Type u} {W : Type v} [DecidableEq V]

/-- The standard geometric realisation `|K|` of `K`: the geometric complex in `V →₀ ℝ` with one
simplex for each simplex of `K`, spanned by the basis vectors of its vertices.  Its polyhedron is
the union of these simplices.

Convention: the basis vectors lie in the finitely supported functions on the vertex type, which is the coordinate space on the vertices when that type is finite; the empty simplex is left out, as in Mathlib.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
abbrev realization (K : PreAbstractSimplicialComplex V) :
    Geometry.SimplicialComplex ℝ (V →₀ ℝ) :=
  Geometry.SimplicialComplex.onFinsupp K

/-- `L` is obtained from `K` by one bistellar (Pachner) move of dimension `n`: there are disjoint
sets `A` and `B` of vertices, `B` nonempty, with `n + 2` vertices in all, such that `A` is a
simplex of `K`, `B` is not one, the link of `A` consists exactly of the nonempty proper subsets of
`B`, and `L` is the flip of `K` along `(A, B)`, that is, `K` with `A * ∂B` replaced by `∂A * B`.

For a single vertex `B = {b}` this says that `A` is maximal and `b` is no vertex of `K`.

Convention: the move is written in link form, replacing `A * ∂B` by `∂A * B`, without the empty simplex, and `K` is any complex, the standard generalisation; on a closed combinatorial `n`-manifold it is the move of the sources and gives one again.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.61
See more: lackenby-algorithms-3-manifold-theory p.8 -/
def IsBistellarMoveOfDim (n : ℕ) (K L : PreAbstractSimplicialComplex V) : Prop :=
  ∃ A B : Finset V, A ∈ K.faces ∧ B.Nonempty ∧ Disjoint A B ∧ B ∉ K.faces ∧
    (K.link A).faces = {t : Finset V | t.Nonempty ∧ t ⊂ B} ∧
    A.card + B.card = n + 2 ∧ L = K.bistellarFlip A B

omit [DecidableEq V] in
/-- `K` and `L` are isomorphic as simplicial complexes: some bijection between their vertex sets
carries the simplices of `K` exactly onto those of `L`.

See more: lackenby-algorithms-3-manifold-theory p.8 -/
def IsIsomorphic (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W) :
    Prop :=
  ∃ e : K.vertices ≃ L.vertices, ∀ s : Finset K.vertices,
    s.map (Function.Embedding.subtype _) ∈ K.faces ↔
      s.map (e.toEmbedding.trans (Function.Embedding.subtype _)) ∈ L.faces

end PreAbstractSimplicialComplex
