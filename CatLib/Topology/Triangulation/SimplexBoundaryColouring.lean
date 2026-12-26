/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Edge colourings of the boundary of the 4-simplex and of the filled triangle.
-/
public import CatLib.Topology.Triangulation.Simplex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # Edge colourings of the boundary of the 4-simplex -/

namespace TriangulationB

/-- The vertices of a simplex in increasing order are given by any strictly increasing
enumeration of them. -/
theorem Simplex.vertex_eq_of_strictMono {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {d : ℕ} (s : T.Simplex d) (f : Fin (d + 1) → Fin T.numVertices) (hf : StrictMono f)
    (hmem : ∀ i, f i ∈ s.1) (i : Fin (d + 1)) : s.vertex i = f i :=
  (congrFun (Finset.orderEmbOfFin_unique s.2.2 hmem hf) i).symm

end TriangulationB
