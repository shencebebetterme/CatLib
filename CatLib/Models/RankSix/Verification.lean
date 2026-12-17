/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.RankSix.Tables
public import CatLib.FusionRing.Table.Invariants

/-! # Verification of the published rank-6 model registry -/

@[expose] public section

namespace CatLib.RankSix

set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- The size of the model registry. -/
theorem model_count : Fintype.card Model = 61 := by decide

/-- All published tensors satisfy the unital, duality and associativity identities. -/
theorem table_laws : ∀ m : Model, (table m).Laws 0 (dual m) := by
  intro m
  cases m <;> decide +kernel

/-- Distinct entries give distinct based isomorphism classes. -/
theorem eq_of_isomorphic {m m' : Model} (h : (table m).Isomorphic (table m')) : m = m' := by
  have distinct : Function.Injective (fun a : Model => (table a).profile) := by
    unfold Function.Injective
    decide +kernel
  exact distinct h.profile_eq

/-- Number of registry entries with two, four, and six self-dual simples. -/
theorem self_dual_distribution :
    [2, 4, 6].map (fun r => (Finset.univ.filter fun m : Model =>
      FusionTable.selfDualCount (dual m) = r).card) = [6, 18, 37] := by decide +kernel

theorem sharp_multiplicity : ∀ m : Model, (table m).multiplicity ≤ 40 ∧
    ((table m).multiplicity = 40 ↔ m = .nearGroupC5) := by decide +kernel

end CatLib.RankSix
