/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:11:35 +08:00
-/
import CatLib.GroupTheory.NilpotentLayer

open CatLib Subgroup

variable {G : Type*} [Group G] [Finite G]

example (S : Subgroup G) [S.Normal] [Group.IsSolvable S]
    (h : ∀ (M F : Subgroup G) (p n : ℕ), M.Normal → F.Normal → M ≤ S → F ≤ M →
      Group.IsNilpotent F → p.Prime → Nat.card M = p ^ n * Nat.card F →
      Group.IsNilpotent M) : Group.IsNilpotent S := by
  by_contra nn
  obtain ⟨M, F, p, n, hM, hF, le, sub, nil, nonnil, hp, eq⟩ :=
    exists_nonnilpotent_layer S nn
  exact nonnil (h M F p n hM hF le sub nil hp eq)

#print axioms exists_nonnilpotent_elementary_layer
#print axioms exists_nonnilpotent_layer
