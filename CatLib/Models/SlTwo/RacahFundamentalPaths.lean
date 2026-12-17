/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:54:16 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFundamental
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Admissible neighbors and boundary zeros in the fundamental matrix

For each admissible column the two possible row entries are the lower and
upper neighbors of `d`. A nonzero entry guarantees that the corresponding
neighbor exists in the alcove and that the other triangle is admissible.
Thus summing over all weights loses no nonzero term, even at the endpoints.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

variable {k : ℕ}

/-- The coefficient at `x = d−1` in column `y`. -/
def fundamentalLower (k a b d y : ℕ) : ℂ :=
  if y < b then -(fundamentalDiagonal k a b d : ℂ) else (fundamentalOff k a b d : ℂ)

/-- The coefficient at `x = d+1` in column `y`. -/
def fundamentalUpper (k a b d y : ℕ) : ℂ :=
  if y < b then (fundamentalOff k a b d : ℂ) else (fundamentalDiagonal k a b d : ℂ)

/-- The two squared entries add to one whenever the external half-perimeter
is integral and `s = p-a`, `t = p-b`, `r = p-d` are nonnegative. -/
theorem fundamental_norm {a b d p : ℕ}
    (hb : b ≤ k) (hd : d ≤ k) (hp : p ≤ k+1)
    (ha' : a ≤ p) (hb' : b ≤ p) (hd' : d ≤ p) (hsum : a+b+d+1 = p+p) :
    fundamentalDiagonal k a b d ^ 2 + fundamentalOff k a b d ^ 2 = 1 := by
  have ht := qNumber_nonneg k (p-b) (by omega)
  have hr := qNumber_nonneg k (p-d) (by omega)
  have hs := qNumber_nonneg k (p-a) (by omega)
  have hq := qNumber_nonneg k (p+1) (by omega)
  have h₁ := qNumber_pos k (b+1) (by omega) (by omega)
  have h₂ := qNumber_pos k (d+1) (by omega) (by omega)
  have add := qNumber_add_mul_add k (p-a) (p-b) (p-d)
  rw [show p-a+(p-b) = d+1 by omega, show d+1+(p-d) = p+1 by omega,
    show p-a+(p-d) = b+1 by omega, mul_comm] at add
  dsimp only [fundamentalDiagonal, fundamentalOff]
  rw [show (a+b+d+1)/2 = p by omega, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← add_div, ← add, div_self (mul_ne_zero h₁.ne' h₂.ne')]

private theorem diag_support {a b d p : ℕ} (hp : p = (a+b+d+1)/2)
    (h : (fundamentalDiagonal k a b d : ℂ) ≠ 0) : b < p ∧ d < p := by
  constructor
  · by_contra! hn
    exact h (by simp [fundamentalDiagonal, ← hp, Nat.sub_eq_zero_of_le hn])
  · by_contra! hn
    exact h (by simp [fundamentalDiagonal, ← hp, Nat.sub_eq_zero_of_le hn])

private theorem off_support {a b d p : ℕ} (hp : p = (a+b+d+1)/2) (hk : p ≤ k+1)
    (h : (fundamentalOff k a b d : ℂ) ≠ 0) : a < p ∧ p ≤ k := by
  constructor
  · by_contra! hn
    exact h (by simp [fundamentalOff, ← hp, Nat.sub_eq_zero_of_le hn])
  · by_contra! hn
    exact h (by simp [fundamentalOff, ← hp, show p+1 = k+2 by omega])

variable (hk : 1 ≤ k) (a b d y : Weight k)
    (hby : (channels k).allows b ⟨1, by omega⟩ y) (hay : (channels k).allows a y d)
include hby hay

/-- A nonzero lower coefficient guarantees an admissible row at `d−1`. -/
theorem fundamentalLower_exists (h : fundamentalLower k a b d y ≠ 0) :
    ∃ z : Weight k, z.val + 1 = d.val ∧ (channels k).allows a b z := by
  rw [allows_one_iff hk] at hby
  rw [allows_iff, fusion_eq_one_iff] at hay
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hay
  set p := (a.val+b.val+d.val+1)/2 with hp
  have hs : a.val < p ∧ b.val < p := by
    unfold fundamentalLower at h
    split at h
    · rw [neg_ne_zero] at h
      have := diag_support hp h
      omega
    · have := off_support hp (by omega) h
      omega
  refine ⟨⟨d.val-1, by omega⟩, ?_, ?_⟩
  · dsimp; omega
  · rw [allows_iff, fusion_eq_one_iff]
    dsimp
    exact ⟨by omega, ⟨p-1, by omega⟩, by omega, by omega, by omega⟩

/-- A nonzero upper coefficient guarantees an admissible row at `d+1`. -/
theorem fundamentalUpper_exists (h : fundamentalUpper k a b d y ≠ 0) :
    ∃ z : Weight k, d.val + 1 = z.val ∧ (channels k).allows a b z := by
  rw [allows_one_iff hk] at hby
  rw [allows_iff, fusion_eq_one_iff] at hay
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hay
  set p := (a.val+b.val+d.val+1)/2 with hp
  have hs : d.val < p ∧ p ≤ k := by
    unfold fundamentalUpper at h
    split at h
    · have := off_support hp (by omega) h
      omega
    · have := diag_support hp h
      omega
  refine ⟨⟨d.val+1, by omega⟩, rfl, ?_⟩
  rw [allows_iff, fusion_eq_one_iff]
  dsimp
  exact ⟨by omega, ⟨p, by omega⟩, by omega, by omega, by omega⟩

/-- The two potential entries of an admissible column have unit squared norm. -/
theorem fundamental_column_norm :
    fundamentalLower k a b d y ^ 2 + fundamentalUpper k a b d y ^ 2 = 1 := by
  rw [allows_one_iff hk] at hby
  rw [allows_iff, fusion_eq_one_iff] at hay
  obtain ⟨_, ⟨_, _⟩, _, _, _⟩ := hay
  have h := fundamental_norm (k := k) (a := a.val) (b := b.val) (d := d.val)
    (p := (a.val+b.val+d.val+1)/2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hc := congrArg Complex.ofReal h
  rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_one] at hc
  unfold fundamentalLower fundamentalUpper
  split
  · rw [neg_sq, hc]
  · rw [add_comm, hc]

end CatLib.SlTwo.Racah
