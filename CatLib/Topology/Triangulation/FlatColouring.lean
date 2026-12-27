/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R580.
-/
module

public import CatLib.Topology.Triangulation.OrdSimplex

@[expose] public section

/-!
# The flat colouring of a framed principal bundle over a triangulated space

Let `T` be a triangulation of a space `X` and `P` a principal `Γ`-bundle over `X` with a chosen
point over every vertex of `T`.  Lifting the edges of `T` gives a flat `Γ`-colouring of `T`.

* `TriangulationB.Simplex.edge_vertex_zero`, `TriangulationB.Simplex.edge_vertex_one`: the
  vertices of an edge of a simplex; `TriangulationB.FlatColouring.instFinite`: finitely many flat
  colourings by a finite group.
-/


namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

namespace Simplex

variable {d : ℕ}

/-- The edge of the simplex `s` that joins its `i`-th vertex to its `j`-th vertex, for `i < j`
in the vertex order of `s`. -/
def edge (s : T.Simplex d) (i j : Fin (d + 1)) (h : i < j) : T.Simplex 1 :=
  ⟨{s.vertex i, s.vertex j},
    (T.complex.isRelLowerSet_faces s.2.1).2
      (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
        (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _)))
      (Finset.insert_nonempty _ _),
    Finset.card_pair (s.vertex.strictMono h).ne⟩

end Simplex

/-- The flat `G`-colourings of the triangulation `T`: the assignments of an element `g_ab` of the
group `G` to every edge of `T`, the edge with vertices `a < b` being directed from `a` to `b`,
such that `g_ab * g_bc = g_ac` on every triangle with vertices `a < b < c`.  These are the flat
`G`-connections on the triangulation, the states of the Dijkgraaf–Witten model. -/
def FlatColouring (T : TriangulationB X) (G : Type*) [Group G] : Type _ :=
  {g : T.Simplex 1 → G // ∀ s : T.Simplex 2,
    g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) = g (s.edge 0 2 (by decide))}

/-- A flat colouring is used as a function on the edges. -/
instance FlatColouring.instCoeFun (T : TriangulationB X) (G : Type*) [Group G] :
    CoeFun (T.FlatColouring G) fun _ => T.Simplex 1 → G :=
  ⟨Subtype.val⟩

/-- The ordered vertices of a `1`-simplex with vertex set `{i, j}`, `i < j`, are `i` and `j`. -/
theorem Simplex.vertex_eq_of_eq_pair (e : T.Simplex 1) {i j : Fin T.numVertices} (hij : i < j)
    (he : e.1 = {i, j}) : e.vertex 0 = i ∧ e.vertex 1 = j := by
  have h := e.vertex_eq_of_strictMono ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact hij | exact absurd hab (by decide))
    (fun x => by rw [he]; fin_cases x <;> simp)
  exact ⟨h 0, h 1⟩

/-- The first vertex of the edge of a simplex from its `i`-th to its `j`-th vertex. -/
theorem Simplex.edge_vertex_zero {d : ℕ} (s : T.Simplex d) (i j : Fin (d + 1)) (h : i < j) :
    (s.edge i j h).vertex 0 = s.vertex i :=
  ((s.edge i j h).vertex_eq_of_eq_pair (s.vertex.strictMono h) rfl).1

/-- The second vertex of the edge of a simplex from its `i`-th to its `j`-th vertex. -/
theorem Simplex.edge_vertex_one {d : ℕ} (s : T.Simplex d) (i j : Fin (d + 1)) (h : i < j) :
    (s.edge i j h).vertex 1 = s.vertex j :=
  ((s.edge i j h).vertex_eq_of_eq_pair (s.vertex.strictMono h) rfl).2

/-- On a triangle with vertices `a < b < c` the colours of a flat colouring satisfy
`g_ab * g_bc = g_ac`. -/
theorem FlatColouring.flat {G : Type*} [Group G] (g : T.FlatColouring G) (s : T.Simplex 2) :
    g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) = g (s.edge 0 2 (by decide)) :=
  g.2 s

/-- Two flat colourings with the same colours are equal. -/
theorem FlatColouring.ext' {G : Type*} [Group G] {g g' : T.FlatColouring G}
    (h : ∀ e, g e = g' e) : g = g' := by
  obtain ⟨f, _⟩ := g
  obtain ⟨f', _⟩ := g'
  have : f = f' := funext h
  subst this
  rfl

/-- A triangulation has finitely many flat colourings by a finite group. -/
instance FlatColouring.instFinite {G : Type*} [Group G] [Finite G] :
    Finite (T.FlatColouring G) :=
  Finite.of_injective (fun g : T.FlatColouring G => g.1) fun _ _ h =>
    FlatColouring.ext' (congrFun h)

end TriangulationB
