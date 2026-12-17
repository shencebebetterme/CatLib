/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.RankFive.Tables
public import CatLib.FusionRing.Table.Invariants

/-! # Verification of the published rank-5 model registry -/

@[expose] public section

namespace CatLib.RankFive

set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- The size of the model registry. -/
theorem model_count : Fintype.card Model = 17 := by decide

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

/-- Number of entries with each possible order of the group of invertibles. -/
theorem invertible_distribution :
    (List.range 5).map (fun j => (Finset.univ.filter fun m : Model =>
      (table m).invertibleCount 0 (dual m) = j + 1).card) = [3, 7, 1, 5, 1] := by
  decide +kernel

theorem sharp_multiplicity : ∀ m : Model, (table m).multiplicity ≤ 4 ∧
    ((table m).multiplicity = 4 ↔ m = .nearGroupC4 ∨ m = .nearGroupKlein) := by decide +kernel

end CatLib.RankFive
