/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The ordered simplices of the complex of a triangulation are its simplices.
-/
public import CatLib.Topology.Triangulation.SimplexBoundaryColouring
public import CatLib.Topology.SimplicialComplex.Ordered

@[expose] public section
/-! # Ordered simplices of the complex of a triangulation -/

open PreAbstractSimplicialComplex

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The set of the two vertices of an edge. -/
theorem Simplex.pair_vertex {T : TriangulationB X} (s : T.Simplex 1) :
    ({s.vertex 0, s.vertex 1} : Finset (Fin T.numVertices)) = s.1 := by
  have h := Finset.map_orderEmbOfFin_univ s.1 s.2.2
  have h2 : (Finset.univ : Finset (Fin (1 + 1))) = {0, 1} := rfl
  rw [h2, Finset.map_insert, Finset.map_singleton] at h
  exact h

/-- The ordered edges of the complex of a triangulation are its edges: the ordered edge `(x, y)`
is the edge with the vertices `x < y`. -/
def ordEdgeEquiv : T.complex.toPreAbstractSimplicialComplex.OrdEdge ≃ T.Simplex 1 where
  toFun e := ⟨{e.1.1, e.1.2}, e.2.2, Finset.card_pair e.2.1.ne⟩
  invFun s := ⟨(s.vertex 0, s.vertex 1), s.vertex.strictMono (by decide), by
    change ({s.vertex 0, s.vertex 1} : Finset (Fin T.numVertices)) ∈ T.faces
    rw [s.pair_vertex]
    exact s.2.1⟩
  left_inv e := by
    have hmono : StrictMono ![e.1.1, e.1.2] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact e.2.1 | exact absurd hij (by decide)
    let s : T.Simplex 1 := ⟨{e.1.1, e.1.2}, e.2.2, Finset.card_pair e.2.1.ne⟩
    have hmem : ∀ i, ![e.1.1, e.1.2] i ∈ s.1 := by
      intro i
      change ![e.1.1, e.1.2] i ∈ ({e.1.1, e.1.2} : Finset _)
      fin_cases i <;> simp
    exact Subtype.ext (Prod.ext (s.vertex_eq_of_strictMono _ hmono hmem 0)
      (s.vertex_eq_of_strictMono _ hmono hmem 1))
  right_inv s := Subtype.ext s.pair_vertex

end TriangulationB
