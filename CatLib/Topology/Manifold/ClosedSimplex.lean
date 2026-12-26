/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Topology.Manifold.Triangulation
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section
/-! # Closed simplices -/

open Set

namespace CatLib.FusionCategory

/-- Closed simplices are closed. -/
theorem isClosed_closedSimplex {V : Type*} [Fintype V] (s : Finset V) :
    IsClosed (closedSimplex s) := by
  have heq : closedSimplex s = CatLib.barycentricSimplex V ∩ ⋂ v ∈ (s : Set V)ᶜ, {x | x v = 0} := by
    ext x
    simp [closedSimplex]
  rw [heq]
  exact (CatLib.isClosed_barycentricSimplex V).inter
    (isClosed_biInter fun v _ ↦ isClosed_eq (continuous_apply v) continuous_const)

end CatLib.FusionCategory
