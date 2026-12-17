/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:37:18 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.PointedGluing

/-! # Theorem 10.6. Attainment of the rank bound at each finite height -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The full conclusion of Theorem 10.6 for every natural number, with
the case of the trivial isotropic subgroup included. -/
theorem theorem_10_6 (n : ℕ) :
    ∃ C : Model, C.rank = 24 * 2^n ∧ C.height = n ∧
      Nat.card (PivotalStructure C.C) = 2^n ∧
      ∀ p : PivotalStructure C.C, orderOf (pivotalSlopeAut ℂ p) = 2^n := by
  obtain ⟨G⟩ := cyclic_gluing (2^n)
  exact ⟨G.B.boundary,CyclicGluing.invariants n G⟩

end CatLib.PivotalHeight
