/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:51:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalArtin

/-! # How adjacent crossings conjugate twists of intervals -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Intervals
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type*} [Group G] {s : ℕ → G} {N : ℕ}

theorem twist_one (i : ℕ) : twist s i 1 = 1 := by simp [twist,wind]

theorem twist_two (i : ℕ) : twist s i 2 = s i ^ 2 := by simp [twist,wind,pow_two]

variable (H : Artin s N)
include H

/-- The missing twist at the far end can be recovered by solving this equation. -/
theorem right_exchange (i l : ℕ) (h : i+l+1 < N) :
    s (i+l) * twist s i (l+1) * (s (i+l))⁻¹ =
    twist s i l * residual s i l 1 1 := by
  have e := residual_slide H i l 0 1 h
  have c : Commute (s (i+l)) (twist s i l) := by
    apply restrict_twist H i l (by omega)
    intro k _ hk
    exact (H.far _ _ hk h).symm
  rw [e]
  simp only [run,Nat.add_zero,mul_one]
  have r : residual s i l 0 1 = (twist s i l)⁻¹ * twist s i (l+1) := by
    simp only [residual,Nat.add_zero,Nat.zero_add,twist_one,show twist s (i+l) 0 = 1 from rfl,inv_one,mul_one]
  rw [r,← mul_assoc,← mul_assoc,c.symm.eq,mul_assoc (s (i+l)) (twist s i l),mul_inv_cancel_left]

theorem left_exchange (i l : ℕ) (h : i+l+1 < N) :
    s i * twist s (i+1) (l+1) * (s i)⁻¹ =
    twist s (i+2) l * ((twist s (i+1) (l+1))⁻¹ * twist s i (l+2)) *
      (twist s i 2)⁻¹ := by
  have c : Commute (s i) (twist s (i+2) l) :=
    restrict_twist H _ _ (by omega) _ fun k _ hk => H.far _ _ (by omega) (by omega)
  rw [twist_two,show twist s i (l+2) = twist s (i+1) (l+1) * wind s i (l+1) from rfl,
    inv_mul_cancel_left,twist,show wind s i (l+1) = s i * wind s (i+1) l * s i from rfl,
    ← mul_assoc,c.eq]
  group

theorem conjugate_mem (P : Subgroup G) (p : ℕ)
    (ht : ∀ i l, p ≤ i → i+l ≤ N → twist s i l ∈ P)
    (k i l : ℕ) (hk : k+1 < N) (pk : p ≤ k) (pi : p ≤ i) (hl : i+l ≤ N) :
    s k * twist s i l * (s k)⁻¹ ∈ P := by
  by_cases z : l = 0
  · simp [z,twist]
  by_cases a : i = k+1
  · subst i
    obtain ⟨l,rfl⟩ : ∃ m, l = m+1 := ⟨l-1,by omega⟩
    rw [left_exchange H _ _ (by omega)]
    exact P.mul_mem (P.mul_mem (ht _ _ (by omega) (by omega)) (P.mul_mem
      (P.inv_mem (ht _ _ (by omega) hl)) (ht _ _ pk (by omega)))) (P.inv_mem (ht _ _ pk hk))
  by_cases b : i+l = k+1
  · obtain ⟨l,rfl⟩ : ∃ m, l = m+1 := ⟨l-1,by omega⟩
    obtain rfl : k = i+l := by omega
    rw [right_exchange H i l hk,residual]
    exact P.mul_mem (ht i l pi (by omega)) (P.mul_mem (P.mul_mem
      (P.mul_mem (P.inv_mem (ht i _ pi hl)) (ht i _ pi (by omega)))
      (P.inv_mem (ht _ _ pk (by omega)))) (ht _ _ pk (by omega)))
  have c : Commute (s k) (twist s i l) := by
    by_cases d : k+1 < i
    · exact restrict_twist H _ _ hl _ fun j hj hj' => H.far _ _ (by omega) (by omega)
    by_cases e : i+l ≤ k
    · exact restrict_twist H _ _ hl _ fun j hj hj' => (H.far _ _ (by omega) hk).symm
    exact (twist_local H i l k hl (by omega) (by omega)).symm
  rw [c.eq,mul_inv_cancel_right]
  exact ht _ _ pi hl

end CatLib.Frobenius.Disk.Intervals
