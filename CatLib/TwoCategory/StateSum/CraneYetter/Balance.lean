/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The tetrahedra of an oriented triangulation of dimension four cancel in pairs.
-/
public import CatLib.Topology.SimplicialComplex.OrdFourSimplex
public import CatLib.Topology.Triangulation.Simplex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases

@[expose] public section
/-! # Cancellation over the tetrahedra of an oriented triangulation -/

namespace CraneYetter

open PreAbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The vertices of a simplex in increasing order are given by any strictly increasing
enumeration of them. -/
theorem vertex_eq_of_strictMono {d : ℕ} (s : T.Simplex d) (f : Fin (d + 1) → Fin T.numVertices)
    (hf : StrictMono f) (hmem : ∀ i, f i ∈ s.1) (i : Fin (d + 1)) : s.vertex i = f i :=
  (congrFun (Finset.orderEmbOfFin_unique s.2.2 hmem hf) i).symm

/-- The set of vertices of a simplex is the image of its increasing enumeration. -/
theorem image_vertex {d : ℕ} (s : T.Simplex d) : Finset.univ.image s.vertex = s.1 :=
  Finset.image_orderEmbOfFin_univ s.1 s.2.2

/-- A simplex is determined by its increasing enumeration. -/
theorem simplex_eq_of_vertex_eq {d : ℕ} {s s' : T.Simplex d}
    (h : ∀ i, s.vertex i = s'.vertex i) : s = s' := by
  refine Subtype.ext ?_
  rw [← image_vertex s, ← image_vertex s']
  exact Finset.image_congr fun i _ => h i

/-- The vertices of the `i`-th face of a simplex, in increasing order, are the vertices of
the simplex other than the `i`-th. -/
theorem vertex_face {d : ℕ} (s : T.Simplex (d + 1)) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    (s.face i).vertex j = s.vertex (i.succAbove j) :=
  vertex_eq_of_strictMono (s.face i) (fun j => s.vertex (i.succAbove j))
    (s.vertex.strictMono.comp (Fin.strictMono_succAbove i))
    (fun j => Finset.mem_erase.2
      ⟨fun h => Fin.succAbove_ne i j (s.vertex.injective h), Finset.orderEmbOfFin_mem _ _ _⟩) j

/-- The image of a function on `Fin 5`. -/
theorem image_univ_five {α : Type*} [DecidableEq α] (f : Fin 5 → α) :
    Finset.univ.image f = {f 0, f 1, f 2, f 3, f 4} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, eq_comm (a := x)]
  rfl

/-- The image of a function on `Fin 4`. -/
theorem image_univ_four {α : Type*} [DecidableEq α] (f : Fin 4 → α) :
    Finset.univ.image f = {f 0, f 1, f 2, f 3} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, eq_comm (a := x)]
  rfl

/-- The enumeration of an ordered 4-simplex is strictly increasing. -/
theorem strictMono_toFun {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (ξ : K.OrdFourSimplex) : StrictMono ξ.toFun := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact ξ.2.1
  · exact ξ.2.2.1
  · exact ξ.2.2.2.1
  · exact ξ.2.2.2.2.1

/-- The enumeration `(a, b, c, d)` of an ordered tetrahedron, as a function on `Fin 4`. -/
def tetFun {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (τ : K.OrdTetrahedron) : Fin 4 → V :=
  ![τ.1.1, τ.1.2.1, τ.1.2.2.1, τ.1.2.2.2]

/-- The enumeration of an ordered tetrahedron is strictly increasing. -/
theorem strictMono_tetFun {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (τ : K.OrdTetrahedron) : StrictMono (tetFun τ) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact τ.2.1
  · exact τ.2.2.1
  · exact τ.2.2.2.1

/-- The 4-simplices of a triangulation are the ordered 4-simplices of its complex: a simplex
with five vertices corresponds to the quintuple of its vertices in increasing order. -/
def ordFourSimplexEquiv :
    T.Simplex 4 ≃ T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex where
  toFun s := ⟨(s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3, s.vertex 4),
    s.vertex.strictMono (by decide), s.vertex.strictMono (by decide),
    s.vertex.strictMono (by decide), s.vertex.strictMono (by decide), by
      have h := image_univ_five (s.vertex : Fin 5 → Fin T.numVertices)
      rw [image_vertex] at h
      exact h ▸ s.2.1⟩
  invFun ξ := ⟨Finset.univ.image ξ.toFun, by
      rw [image_univ_five]
      exact ξ.2.2.2.2.2, by
      rw [Finset.card_image_of_injective _ (strictMono_toFun ξ).injective]
      rfl⟩
  left_inv s := by
    refine Subtype.ext ?_
    change Finset.univ.image ![s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3, s.vertex 4] = s.1
    rw [← image_vertex s]
    refine Finset.image_congr fun i _ => ?_
    fin_cases i <;> rfl
  right_inv ξ := by
    refine Subtype.ext ?_
    have h := vertex_eq_of_strictMono
      (⟨Finset.univ.image ξ.toFun, by
        rw [image_univ_five]
        exact ξ.2.2.2.2.2, by
        rw [Finset.card_image_of_injective _ (strictMono_toFun ξ).injective]
        rfl⟩ : T.Simplex 4) ξ.toFun (strictMono_toFun ξ)
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change (_, _, _, _, _) = (ξ.toFun 0, ξ.toFun 1, ξ.toFun 2, ξ.toFun 3, ξ.toFun 4)
    rw [h 0, h 1, h 2, h 3, h 4]

/-- The enumeration of the ordered 4-simplex of a simplex is its increasing enumeration. -/
theorem toFun_ordFourSimplexEquiv (s : T.Simplex 4) (i : Fin 5) :
    (ordFourSimplexEquiv s).toFun i = s.vertex i := by
  fin_cases i <;> rfl

/-- The tetrahedra of a triangulation are the ordered tetrahedra of its complex: a simplex
with four vertices corresponds to the quadruple of its vertices in increasing order. -/
def ordTetrahedronEquiv :
    T.Simplex 3 ≃ T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron where
  toFun s := ⟨(s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3),
    s.vertex.strictMono (by decide), s.vertex.strictMono (by decide),
    s.vertex.strictMono (by decide), by
      have h := image_univ_four (s.vertex : Fin 4 → Fin T.numVertices)
      rw [image_vertex] at h
      exact h ▸ s.2.1⟩
  invFun τ := ⟨Finset.univ.image (tetFun τ), by
      rw [image_univ_four]
      exact τ.2.2.2.2, by
      rw [Finset.card_image_of_injective _ (strictMono_tetFun τ).injective]
      rfl⟩
  left_inv s := by
    refine Subtype.ext ?_
    change Finset.univ.image ![s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3] = s.1
    rw [← image_vertex s]
    refine Finset.image_congr fun i _ => ?_
    fin_cases i <;> rfl
  right_inv τ := by
    refine Subtype.ext ?_
    have h := vertex_eq_of_strictMono
      (⟨Finset.univ.image (tetFun τ), by
        rw [image_univ_four]
        exact τ.2.2.2.2, by
        rw [Finset.card_image_of_injective _ (strictMono_tetFun τ).injective]
        rfl⟩ : T.Simplex 3) (tetFun τ) (strictMono_tetFun τ)
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    change (_, _, _, _) = (tetFun τ 0, tetFun τ 1, tetFun τ 2, tetFun τ 3)
    rw [h 0, h 1, h 2, h 3]

/-- The five faces of the ordered 4-simplex of a simplex are the ordered tetrahedra of its
faces. -/
theorem face_ordFourSimplexEquiv (s : T.Simplex 4) :
    (ordFourSimplexEquiv s).face0 = ordTetrahedronEquiv (s.face 0) ∧
      (ordFourSimplexEquiv s).face1 = ordTetrahedronEquiv (s.face 1) ∧
      (ordFourSimplexEquiv s).face2 = ordTetrahedronEquiv (s.face 2) ∧
      (ordFourSimplexEquiv s).face3 = ordTetrahedronEquiv (s.face 3) ∧
      (ordFourSimplexEquiv s).face4 = ordTetrahedronEquiv (s.face 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine Subtype.ext ?_ <;>
    change (_, _, _, _) = ((s.face _).vertex 0, (s.face _).vertex 1, (s.face _).vertex 2,
      (s.face _).vertex 3) <;>
    rw [vertex_face, vertex_face, vertex_face, vertex_face] <;> rfl

/-- The ordered 4-simplex of a simplex belongs to the set `P` of the 4-simplices of sign `1`
exactly when the simplex has sign `1`. -/
theorem ordFourSimplexEquiv_mem_iff (oT : T.Orientation 4)
    (P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1)
    (s : T.Simplex 4) : ordFourSimplexEquiv s ∈ P ↔ oT.sign s = 1 := by
  rw [hP]
  constructor
  · rintro ⟨s', hs', h1⟩
    have : s' = s := simplex_eq_of_vertex_eq fun i => by rw [hs', toFun_ordFourSimplexEquiv]
    exact this ▸ h1
  · intro h1
    exact ⟨s, fun i => (toFun_ordFourSimplexEquiv s i).symm, h1⟩

end CraneYetter
