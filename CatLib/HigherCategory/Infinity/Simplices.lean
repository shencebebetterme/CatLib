/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

@[expose] public section
/-! # Distinguished simplices of boundaries and horns -/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- The vertex `i` of the boundary `∂Δ[n + 1]`. -/
def boundaryVertex (n : ℕ) (i : Fin (n + 2)) : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by simp [boundary_obj_eq_univ]⟩

end InfinityCat
