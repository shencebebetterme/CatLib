/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic

/-! # The rank-two central induction matrix

The two rows of the induction matrix are recorded as a multiset of columns,
so the result is independent of the ordering of the central simples.
-/

@[expose] public section

namespace CatLib.RankTwo

private theorem le_column_sum {s : Multiset (ℕ × ℕ)} (f : ℕ × ℕ → ℕ)
    {c : ℕ × ℕ} (hc : c ∈ s) : f c ≤ (s.map f).sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hc
  simp

/-- Equation (3.1) forces the four columns in §3. The hypotheses specify the unit
column, the nonvanishing of each image under the forgetful functor, and the three
independent entries of `MMᵀ`. -/
theorem induction_columns (n : ℕ) (M : Multiset (ℕ × ℕ))
    (hunit : (1, 0) ∈ M) (hnz : (0, 0) ∉ M)
    (h₁₁ : (M.map (fun c => c.1 ^ 2)).sum = 2)
    (h₁₂ : (M.map (fun c => c.1 * c.2)).sum = n)
    (h₂₂ : (M.map (fun c => c.2 ^ 2)).sum = n ^ 2 + 2) :
    M = {(1, 0), (1, n), (0, 1), (0, 1)} := by
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hunit
  simp at h₁₁ h₁₂ h₂₂
  obtain ⟨c, hc, hpos⟩ : ∃ c ∈ s, c.1 ≠ 0 := by
    by_contra! h
    have hz := Multiset.map_congr (s := s) (t := s) (f := fun c => c.1 ^ 2)
      (g := fun _ => (0 : ℕ)) rfl (fun c hc => by simp [h c hc])
    simp [hz] at h₁₁
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hc
  simp at h₁₁ h₁₂ h₂₂
  have hc1 : c.1 = 1 := by
    have hle : c.1 ≤ c.1 ^ 2 := by simpa only [sq] using Nat.le_mul_self c.1
    omega
  rw [hc1] at h₁₁ h₁₂
  simp at h₁₁ h₁₂
  have hzsum : (r.map (fun c => c.1 ^ 2)).sum = 0 := by omega
  have hzero (p : ℕ × ℕ) (hp : p ∈ r) : p.1 = 0 := by
    have hb := le_column_sum (fun p => p.1 ^ 2) hp
    simp [hzsum] at hb
    exact hb
  have hmixed := Multiset.map_congr (s := r) (t := r) (f := fun p => p.1 * p.2)
    (g := fun _ => (0 : ℕ)) rfl (fun p hp => by simp [hzero p hp])
  simp [hmixed] at h₁₂
  rw [h₁₂] at h₂₂
  have hsum : (r.map (fun p => p.2 ^ 2)).sum = 2 := by omega
  have hone (p : ℕ × ℕ) (hp : p ∈ r) : p = (0, 1) := by
    have hp1 := hzero p hp
    have hp2 : p.2 ≠ 0 := by
      intro h
      have he : p = (0, 0) := Prod.ext hp1 h
      exact hnz (by simp [← he, hp])
    have hb := le_column_sum (fun p => p.2 ^ 2) hp
    rw [hsum] at hb
    have hpos := Nat.pos_of_ne_zero hp2
    have hbound : p.2 ≤ 1 := by
      by_contra! h
      nlinarith [Nat.mul_self_le_mul_self h]
    exact Prod.ext hp1 (by change p.2 = 1; omega)
  have hr := Multiset.eq_replicate_of_mem hone
  have hcard : r.card = 2 := by
    conv at hsum => lhs; rw [hr]
    simpa using hsum
  rw [hcard] at hr
  rw [hr, show c = (1, n) from Prod.ext hc1 h₁₂]
  rfl

end CatLib.RankTwo
