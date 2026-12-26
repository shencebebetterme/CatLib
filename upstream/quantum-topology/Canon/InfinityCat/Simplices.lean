/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

@[expose] public section
/-!
# Distinguished simplices of boundaries and horns

Names for the vertices of the boundary `∂Δ[n + 1]` and for the edge from the vertex `0` to
the vertex `1` in the horn `Λ[n + 2, 0]`.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- The vertex `i` of the boundary `∂Δ[n + 1]`. -/
def boundaryVertex (n : ℕ) (i : Fin (n + 2)) : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by simp [boundary_obj_eq_univ]⟩

/-- The edge of the horn `Λ[n + 2, 0]` joining the vertices `0` and `1`. -/
def hornInitialEdge (n : ℕ) : (Λ[n + 2, 0] : SSet.{u}) _⦋1⦌ :=
  horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
    refine (Finset.card_le_two (a := (0 : Fin (n + 3))) (b := 1)).trans' ?_ |>.trans (by omega)
    simp)

end InfinityCat
