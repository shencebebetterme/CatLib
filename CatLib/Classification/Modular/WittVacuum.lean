/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:53:10 +08:00
-/
module

public import CatLib.Classification.Modular.WittRanks

/-! # Adding the vacuum to the low-rank Witt classification

Rank one has one braided class, realized by graded spaces for the trivial
group. In ranks two through five the same Witt class occurs only at rank
four, with four distinct braided representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory ModularRankModel TensorCategory LowRankPointed AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem wittAt_one : wittAt 1 = {0} := by
  ext w
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨P,rfl⟩ := mem_wittAt_iff.mp h
    exact RibbonStructure.IsModular.wittClass_eq_zero_of_rank_one
      (r := P.twist) P.modular.modular P.rank_eq
  · rintro rfl
    let v : cocycles Unit ℂˣ := 1
    have m := RibbonModel.isModular v (fun _ _ => Subsingleton.elim _ _)
    have one : Nat.card (SimpleClass (RibbonModel v)) = 1 :=
      (Nat.card_congr (RibbonModel.labels v).symm).trans (by simp)
    rw [← m.wittClass_eq_zero_of_rank_one one]
    exact mem_wittAt m one

theorem one_witt (q : BraidedClasses.{1} 1) : q.witt = 0 := by
  have h : q.witt ∈ wittAt 1 := ⟨q,rfl⟩
  rwa [wittAt_one,Set.mem_singleton_iff] at h

theorem one_braided_class : Nat.card (BraidedClasses.{1} 1) = 1 := by
  obtain ⟨q,_⟩ := (show (0 : WittGroup ℂ) ∈ wittAt 1 by rw [wittAt_one]; simp)
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩,⟨q⟩⟩
  refine Quotient.inductionOn₂ x y ?_
  intro P Q
  have E := (braided_equivalent_vec_iff_rank_one ℂ).mpr P.rank_eq
  have F := (braided_equivalent_vec_iff_rank_one ℂ).mpr Q.rank_eq
  exact Quotient.sound ((isBraidedEquivalent_iff_nonempty ℂ _ _).mp (E.trans F.symm))

theorem zero_mem_wittAt_iff {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 5) :
    0 ∈ wittAt n ↔ n = 1 ∨ n = 4 := by
  by_cases one : n = 1
  · simp [one,wittAt_one]
  rw [or_iff_right one]
  constructor
  · rintro ⟨q,z⟩
    exact ((witt_zero_iff (by omega) hi q).mp z).1
  rintro rfl
  exact ⟨_,Four.witt (Four.pointed false)⟩

/-- All coincidences between different ranks, including the vacuum. -/
theorem common_witt_with_one_iff {n k : ℕ} (lo : 1 ≤ n) (lt : n < k) (hi : k ≤ 5)
    {w : WittGroup ℂ} :
    w ∈ wittAt n ∧ w ∈ wittAt k ↔
      (n = 1 ∧ k = 4 ∧ w = 0) ∨
      (n = 3 ∧ k = 5 ∧ ∃ i, Three.value i = w) := by
  by_cases one : n = 1
  · subst n
    simp only [wittAt_one,Set.mem_singleton_iff,false_and,or_false,true_and,
      show ¬ (1:ℕ) = 3 by decide]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨((zero_mem_wittAt_iff lt.le hi).mp h).resolve_left (by omega),rfl⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨rfl,(zero_mem_wittAt_iff lt.le hi).mpr (.inr rfl)⟩
  rw [or_iff_right (fun h => one h.1)]
  exact common_witt_iff (by omega) lt hi

end CatLib.LowRankModular
