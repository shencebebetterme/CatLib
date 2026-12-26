/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Crane–Yetter state sum of trivially braided ℤ/2-graded vector spaces and homology mod 2.
-/
public import CatLib.TwoCategory.StateSum.CraneYetter.Balance
public import CatLib.Topology.Triangulation.OrdSimplex

@[expose] public section
/-! # The state sum of trivially braided `ℤ/2`-graded vector spaces -/

universe u

open PreAbstractSimplicialComplex

namespace CraneYetter

section Triangle

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The ordered triangles of the complex of a triangulation are its simplices of dimension 2: a
simplex corresponds to the triple of its vertices in increasing order. -/
def ordTriangleEquivSimplex :
    T.Simplex 2 ≃ T.complex.toPreAbstractSimplicialComplex.OrdTriangle where
  toFun s := ⟨(s.vertex 0, s.vertex 1, s.vertex 2), s.vertex.strictMono (by decide),
    s.vertex.strictMono (by decide), by
      have h := image_vertex s
      have hu : (Finset.univ : Finset (Fin (2 + 1))) = {0, 1, 2} := rfl
      rw [hu, Finset.image_insert, Finset.image_insert, Finset.image_singleton] at h
      exact h ▸ s.2.1⟩
  invFun t := ⟨{t.1.1, t.1.2.1, t.1.2.2}, t.2.2.2, by
      rw [Finset.card_insert_of_notMem, Finset.card_pair t.2.2.1.ne]
      simp [t.2.1.ne, (t.2.1.trans t.2.2.1).ne]⟩
  left_inv s := by
    refine Subtype.ext ?_
    have h := image_vertex s
    have hu : (Finset.univ : Finset (Fin (2 + 1))) = {0, 1, 2} := rfl
    rw [hu, Finset.image_insert, Finset.image_insert, Finset.image_singleton] at h
    exact h
  right_inv t := by
    refine Subtype.ext ?_
    have hmono : StrictMono ![t.1.1, t.1.2.1, t.1.2.2] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact t.2.1
        | exact t.2.2.1
        | exact t.2.1.trans t.2.2.1
        | exact absurd hij (by decide)
    have h := vertex_eq_of_strictMono
      (⟨{t.1.1, t.1.2.1, t.1.2.2}, t.2.2.2, by
        rw [Finset.card_insert_of_notMem, Finset.card_pair t.2.2.1.ne]
        simp [t.2.1.ne, (t.2.1.trans t.2.2.1).ne]⟩ : T.Simplex 2) ![t.1.1, t.1.2.1, t.1.2.2]
      hmono (fun i => by fin_cases i <;> simp)
    change (_, _, _) = (![t.1.1, t.1.2.1, t.1.2.2] 0, ![t.1.1, t.1.2.1, t.1.2.2] 1,
      ![t.1.1, t.1.2.1, t.1.2.2] 2)
    rw [h 0, h 1, h 2]

end Triangle

end CraneYetter
