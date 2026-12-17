/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:14:01 +08:00
-/
import CatLib.Models.GradedVec.Twist.TwinUnitary

/-! Standalone clients for unitary gauges of block embeddings. -/

open CatLib

variable {G : Type*} [Group G] {ω : G → G → G → ℂˣ}
    {P D : TwistedEtaleDatum ω} {x y : G}
    (u : IsUnitaryAssociator ω) (hP : P.IsUnitary) (hD : D.IsUnitary)
include u hP hD

-- In the finite-group setting, restricting to U(1) gives the same order.
example [Finite G] :
    (∃ c, P.BlockEmbedding D x y c) ↔
      ∃ c : G → ℂˣ, (∀ a, ‖(c a : ℂ)‖ = 1) ∧ P.BlockEmbedding D x y c := by
  constructor
  · rintro ⟨c, e⟩
    exact e.exists_unitary u hP hD
  · rintro ⟨c, _, e⟩
    exact ⟨c, e⟩

-- Even if G is infinite, finite support suffices to preserve all nonzero lines.
example [Finite (P.supportAt x)] {c : G → ℂˣ} (e : P.BlockEmbedding D x y c) :
    ∃ d : G → ℂˣ, P.BlockEmbedding D x y d ∧
      ∀ a : P.supportAt x, d a = c a ∧ ‖(c a : ℂ)‖ = 1 := by
  obtain ⟨d, _, emb, eq⟩ := e.exists_unitary_eqOn u hP hD
  exact ⟨d, emb, fun a => ⟨eq a a.property, e.product.unitary_on_support u hP hD a.property⟩⟩

#print axioms CatLib.TwistedEtaleDatum.MatchesProduct.unitary_on_support
#print axioms CatLib.TwistedEtaleDatum.BlockEmbedding.exists_unitary_eqOn
#print axioms CatLib.TwistedEtaleDatum.BlockEmbedding.exists_unitary
