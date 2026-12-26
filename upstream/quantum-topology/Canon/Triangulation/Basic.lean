/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite simplicial triangulations of topological spaces.
-/
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import CatLib.Topology.Barycentric
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section
/-! # Triangulations of topological spaces -/

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι]

/-- The closed face of the standard simplex of `ι → ℝ` spanned by the vertices in `s`: the points
with non-negative coordinates of sum one that vanish at every index outside `s`. -/
def closedFace (s : Finset ι) : Set (ι → ℝ) :=
  {x | x ∈ CatLib.barycentricSimplex ι ∧ ∀ i, i ∉ s → x i = 0}

/-- The geometric realisation of one of Mathlib's abstract simplicial complexes `K` on a finite
vertex type `ι`, as a subset of `ι → ℝ`: the union, over the faces `s` of `K`, of the closed faces
of the standard simplex spanned by `s`. -/
abbrev stdRealization (K : AbstractSimplicialComplex ι) : Set (ι → ℝ) :=
  ⋃ s ∈ K.faces, closedFace s

end AbstractSimplicialComplex

/-- A (finite, simplicial) triangulation of a topological space `X`: a finite simplicial complex
on the vertices `0, …, numVertices - 1`, given by the family `faces` of the vertex sets of its
simplices, together with a homeomorphism onto `X` from its geometric realisation, the union of the
closed faces of the standard simplex spanned by the simplices.  The dimension is not restricted;
for a triangulation of a `3`-manifold the tetrahedra are the simplices with four vertices.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.40
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60
Convention: the complex is finite, so the space is compact, and is given by the nonempty vertex sets of its simplices (the empty set is not one); its realisation is the standard one, the union in ℝ^numVertices of the convex hulls of the basis vectors of the simplices; the space need not be a manifold. -/
structure TriangulationB (X : Type*) [TopologicalSpace X] where
  /-- The number of vertices of the triangulation. -/
  numVertices : ℕ
  /-- The simplices of the triangulation, each given by the set of its vertices. -/
  faces : Set (Finset (Fin numVertices))
  /-- A simplex has at least one vertex. -/
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  /-- A nonempty set of vertices of a simplex is a simplex (a face of it). -/
  down_closed : ∀ s ∈ faces, ∀ t : Finset (Fin numVertices), t ⊆ s → t.Nonempty → t ∈ faces
  /-- Every vertex is a simplex. -/
  singleton_mem : ∀ v : Fin numVertices, {v} ∈ faces
  /-- The homeomorphism from the geometric realisation of the complex onto the space. -/
  toHomeomorph : ↥(⋃ s ∈ faces, AbstractSimplicialComplex.closedFace s) ≃ₜ X

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- The simplicial complex of a triangulation as a term of Mathlib's `AbstractSimplicialComplex`:
its faces are the simplices of the triangulation.  The homeomorphism of the triangulation is
defined on its realisation.

See more: standard textbooks
Convention: the value is a term of Mathlib's structure `AbstractSimplicialComplex`, a family of nonempty finite sets of vertices that contains every nonempty subset of its members and every single vertex; its faces are exactly the simplices of the triangulation. -/
abbrev complex (T : TriangulationB X) : AbstractSimplicialComplex (Fin T.numVertices) where
  faces := T.faces
  isRelLowerSet_faces := fun s hs =>
    ⟨T.nonempty_of_mem s hs, fun t hts ht => T.down_closed s hs t hts ht⟩
  singleton_mem := T.singleton_mem

/-- The triangulation of `X` given by one of Mathlib's abstract simplicial complexes on the
vertices `0, …, n - 1` and a homeomorphism from its realisation onto `X`. -/
abbrev ofHomeomorph {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (e : K.stdRealization ≃ₜ X) :
    TriangulationB X where
  numVertices := n
  faces := K.faces
  nonempty_of_mem _ hs := (K.isRelLowerSet_faces hs).1
  down_closed _ hs _ hts ht := (K.isRelLowerSet_faces hs).2 hts ht
  singleton_mem := K.singleton_mem
  toHomeomorph := e

end TriangulationB
