/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:27:02 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.SmallRank
public import CatLib.FusionCategory.Finiteness.RankTransfer

/-! # Uniform tensor finiteness through rank three

The bound for rank three also treats families containing several ranks at
once. Transfer only the rank and dimension to apply the complex bound,
and use rigidity over the original field. This gives the family statements
of quantum-topology R831–832 (4934c65) without assuming pivotality.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
universe u v

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- The sharp rank-three FP dimension bound is valid in characteristic zero. -/
theorem fusionGlobalFPDim_le_of_rank_le_three_over {C : Type*} [Category* C]
    [FusionCategory k C] (hr : Nat.card (SimpleClass C) ≤ 3) :
    fusionGlobalFPDim (C := C) k ≤ 6 + 2 * Real.sqrt 3 := by
  obtain ⟨D, _, _, ⟨e⟩, eq⟩ := exists_complex_dimensions k (C := C)
  rw [eq]
  exact fusionGlobalFPDim_le_of_rank_le_three ((Nat.card_congr e) ▸ hr)

/-- A single bound for all tensor classes of rank at most three over `k`.
Neither a pivotal structure nor an ordering of the simple objects is required. -/
theorem exists_tensor_bound_of_rank_le_three :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, FusionCategory k (C i)], (∀ i, Nat.card (SimpleClass (C i)) ≤ 3) →
      ∃ i j, i ≠ j ∧ ∃ E : C i ≌ C j, E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨N, h⟩ := exists_tensor_bound_of_dimension.{u,v} k (6 + 2 * Real.sqrt 3)
  exact ⟨N, fun C _ _ hr => h C fun i => fusionGlobalFPDim_le_of_rank_le_three_over k (hr i)⟩

end CatLib
