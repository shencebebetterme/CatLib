/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:49:02 +08:00
-/
import CatLib.FusionCategory.Finiteness.RankTransfer

/-! # Braided rank finiteness without chosen duals or universe bounds -/

open CategoryTheory CatLib CatLib.TensorCategory

universe u v w

example (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (r : ℕ) :
    ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, BraidedCategory (D i)] [∀ i, AdmitsFusion k (D i)],
      (∀ i, Nat.card (SimpleClass (D i)) = r) →
        ∃ i j, i ≠ j ∧ IsBraidedEquivalent k (D i) (D j) := by
  obtain ⟨N, h⟩ := BraidedRankModel.exists_bound_of_rank_le.{u,v,w} k r
  refine ⟨N, fun D _ _ _ _ _ _ hr => ?_⟩
  let : ∀ i, RigidCategory (D i) := fun i => AdmitsMultitensor.rigidCategory k _
  let : ∀ i, FusionCategory k (D i) := fun i => AdmitsFusion.withDuals k _
  obtain ⟨i, j, ne, ⟨e⟩⟩ := h D (fun i => (hr i).le)
  exact ⟨i, j, ne, e.equiv.functor, e.braided, IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩

#print axioms CatLib.BraidedRankModel.exists_bound_of_rank_le
