/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:38:16 +08:00
-/
module

public import CatLib.Classification.Modular.SuperWittRanks

/-! # The overlap of the small-rank super-Witt classes

The lines at three occur again in rank five. The vacuum is the only
new overlap, between the Ising and even Ising residues.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open SuperWitt LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem SuperLabel.vacuum : value (.inl (.inl ())) = 0 := by
  change baseChange ℂ (FiniteLabel.value (.inl 0)) = 0
  simp

variable {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5)
include lo hi

theorem zero_mem_superWittAt_iff : 0 ∈ superWittAt n ↔ n = 3 ∨ n = 4 := by
  rw [← SuperLabel.vacuum,SuperLabel.mem_iff lo hi]
  rfl

theorem SuperLabel.lift_mem_iff (i : SuperLabel) (h : i.value ≠ 0) :
    i.lift.value ∈ wittAt n ↔ i.value ∈ superWittAt n := by
  rw [GeneratorLabel.mem_iff _ lo hi,SuperLabel.mem_iff lo hi]
  rcases i with (u|v)|w
  · exact (h vacuum).elim
  · rfl
  rfl

omit hi in
theorem common_super_iff {k : ℕ} (lt : n < k) (top : k ≤ 5) {w : SuperWittGroup ℂ} :
    w ∈ superWittAt n ∧ w ∈ superWittAt k ↔
      n = 3 ∧ ((k = 4 ∧ w = 0) ∨ (k = 5 ∧ ∃ i, baseChange ℂ (Three.value i) = w)) := by
  have a := lt.le.trans top
  have b := lo.trans lt.le
  constructor
  · rintro ⟨x,y⟩
    by_cases e : w = 0
    · rw [e,zero_mem_superWittAt_iff lo a] at x
      rw [e,zero_mem_superWittAt_iff b top] at y
      exact ⟨by omega,.inl ⟨by omega,e⟩⟩
    obtain ⟨i,rfl⟩ := super_generator_at x lo a
    obtain ⟨s,t,j,u⟩ := (common_witt_iff lo lt top).mp
      ⟨(i.lift_mem_iff lo a e).mpr x,(i.lift_mem_iff b top e).mpr y⟩
    exact ⟨s,.inr ⟨t,j,congrArg (baseChange ℂ) u⟩⟩
  rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,i,rfl⟩⟩
  · exact ⟨(zero_mem_superWittAt_iff lo a).mpr (.inl rfl),
      (zero_mem_superWittAt_iff b top).mpr (.inr rfl)⟩
  obtain ⟨x,y⟩ := (common_witt_iff lo lt top).mpr ⟨rfl,rfl,i,rfl⟩
  exact ⟨⟨_,x,rfl⟩,⟨_,y,rfl⟩⟩

end CatLib.LowRankModular
