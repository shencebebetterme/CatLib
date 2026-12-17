/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.Basic

/-! # Integral invariants for distinguishing the model tables -/

@[expose] public section

namespace CatLib.FusionTable

variable {n : ℕ}

/-- Four contractions of the structure tensor. The third counts pairs of
constituents of basis squares that have the same output label. -/
def profile (t : CatLib.FusionTable n) : ℕ × ℕ × ℕ × ℕ :=
  (∑ i, t i i i, ∑ i, ∑ k, t i i k ^ 2,
    ∑ k, (∑ i, t i i k) ^ 2, ∑ i, ∑ j, ∑ k, t i j k)

theorem Isomorphic.profile_eq {t s : CatLib.FusionTable n} (h : t.Isomorphic s) :
    t.profile = s.profile := by
  obtain ⟨e, he⟩ := h
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply Fintype.sum_equiv e
    exact fun i => he i i i
  · apply Fintype.sum_equiv e
    intro i
    exact Fintype.sum_equiv e _ _ fun k => congrArg (· ^ 2) (he i i k)
  · apply Fintype.sum_equiv e
    intro k
    exact congrArg (· ^ 2) (Fintype.sum_equiv e _ _ fun i => he i i k)
  · apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv e
    intro j
    exact Fintype.sum_equiv e _ _ (he i j)

end CatLib.FusionTable
