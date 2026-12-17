/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:26:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfileExchange

/-! # Counting ordinary strands with nontrivial projective motion -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Profile
open ArtinBraid BraidPadding ColoredBraid Module Disk Disk.Intervals
set_option maxHeartbeats 850000
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

def support : Finset ℕ := (Finset.range n).filter fun i => ¬ Idle ρ i

theorem support_le : (support ρ).card ≤ n := by
  simpa [support] using Finset.card_le_card (Finset.filter_subset (fun i => ¬ Idle ρ i) (Finset.range n))

theorem le_support {k : ℕ} (h : k ≤ n) (active : Active ρ k) : k ≤ (support ρ).card := by
  rw [← Finset.card_range k]
  apply Finset.card_le_card
  intro i hi
  have l := Finset.mem_range.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),active i l⟩

theorem support_swap {i : ℕ} (hi : i+1 < n) (off : Idle ρ i) :
    (support (Forget.permuted ρ (strand n i))).card ≤ (support ρ).card := by
  apply Finset.card_le_card_of_injOn (fun j => if j = i then i+1 else j)
  · intro j hj
    obtain ⟨r,ne⟩ := Finset.mem_filter.mp hj
    have jn := Finset.mem_range.mp r
    have nz : j ≠ i+1 := by
      intro e
      subst j
      exact ne (shift hi off)
    dsimp only
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by split <;> omega),?_⟩
    intro idle
    apply ne
    intro t ht
    rw [exchange hi off ht (by omega),exchange hi off ht (by omega)]
    have b : jump i t ≤ n := by unfold jump; split <;> omega
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl] at idle
      simpa [jump] using (off _ b).trans (idle _ b)
    rw [ite_eq_right e] at idle
    rw [show jump i j = j from ite_eq_right (by omega),
      show jump i (j+1) = j+1 from ite_eq_right (by omega)]
    exact idle _ b
  intro x hx y hy e
  have ne (j) (hj : j ∈ support (Forget.permuted ρ (strand n i))) : j ≠ i+1 := by
    rintro rfl
    exact (Finset.mem_filter.mp hj).2 (shift hi off)
  have := ne x hx
  have := ne y hy
  dsimp only at e
  split_ifs at e <;> omega

end CatLib.Frobenius.External.Profile
