/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:14:16 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.LineCount
public import CatLib.GroupTheory.Dihedral.Rotations
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Four simple representations of D₁₀ and A₄

The linear characters use respectively two and three units of the
regular representation's dimension. The remaining sum of squares
forces two degree-two simples in the first case and one degree-three
simple in the second.
-/

@[expose] public section
namespace CatLib.RankFour
open CategoryTheory FiniteGroupRepresentations Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 570000

private lemma rank_from_squares {J : Type*} [Fintype J] (d : J → ℕ) (pos : ∀ i, 0 < d i)
    (data : (Nat.card {i // d i = 1} = 2 ∧ ∑ i, d i ^ 2 = 10) ∨
      (Nat.card {i // d i = 1} = 3 ∧ ∑ i, d i ^ 2 = 12)) :
    Nat.card J = 4 := by
  let s := univ.filter fun i => d i = 1
  let t := univ.filter fun i => ¬ d i = 1
  have lines : Nat.card {i // d i = 1} = s.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have mass : s.card + ∑ i ∈ t, d i ^ 2 = ∑ i, d i ^ 2 := by
    have eq : ∑ i ∈ s, d i ^ 2 = s.card := by
      have v : ∑ i ∈ s, d i ^ 2 = ∑ _ ∈ s, 1 := sum_congr rfl fun i hi =>
        by rw [(mem_filter.mp hi).2,one_pow]
      simpa using v
    exact (congrArg (· + ∑ i ∈ t, d i ^ 2) eq.symm).trans
      (sum_filter_add_sum_filter_not univ (fun i => d i = 1) (fun i => d i ^ 2))
  have count : Nat.card J = s.card + t.card := by
    rw [Nat.card_eq_fintype_card,← card_univ]
    exact (card_filter_add_card_filter_not (s := univ) (fun i => d i = 1)).symm
  have two (i : J) (hi : i ∈ t) : 2 ≤ d i := by
    have ne := (mem_filter.mp hi).2
    have := pos i
    omega
  have all_two (h : ∀ i ∈ t, d i ≤ 2) : ∑ i ∈ t, d i ^ 2 = t.card * 4 := by
    have e : ∑ i ∈ t, d i ^ 2 = ∑ _ ∈ t, 4 := by
      exact sum_congr rfl fun i hi => by rw [le_antisymm (h i hi) (two i hi)]; decide
    simpa only [sum_const,smul_eq_mul] using e
  rcases data with ⟨c,sum⟩ | ⟨c,sum⟩
  · have eq : ∑ i ∈ t, d i ^ 2 = 8 := by omega
    have small (i : J) (hi : i ∈ t) : d i ≤ 2 := by
      have h := (single_le_sum (f := fun j => d j ^ 2) (fun _ _ => Nat.zero_le _) hi).trans_eq eq
      by_contra! g
      have : 3 ≤ d i := g
      nlinarith only [this,h]
    have := all_two small
    omega
  · have eq : ∑ i ∈ t, d i ^ 2 = 9 := by omega
    obtain ⟨i,hi,lt⟩ : ∃ i ∈ t, 2 < d i := by
      by_contra! h
      have := all_two h
      omega
    rw [← sum_erase_add _ _ hi] at eq
    have low : 9 ≤ d i ^ 2 := by have : 3 ≤ d i := lt; nlinarith
    have empty : t.erase i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      have h := single_le_sum (f := fun l => d l ^ 2) (fun _ _ => Nat.zero_le _) hj
      have : 0 < d j ^ 2 := pow_pos (pos j) _
      omega
    have erase := card_erase_of_mem hi
    rw [empty,card_empty] at erase
    have := card_pos.mpr (show t.Nonempty from ⟨i,hi⟩)
    omega

private theorem rep_rank (G : Type) [Group G] [Fintype G]
    (data : (Nat.card G = 10 ∧ Nat.card (commutator G) = 5) ∨
      (Nat.card G = 12 ∧ Nat.card (commutator G) = 4)) :
    Nat.card (SimpleClass (FDRep ℂ G)) = 4 := by
  let : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let := SimpleClass.fintype ℂ (FDRep ℂ G)
  let d (i : SimpleClass (FDRep ℂ G)) := Module.finrank ℂ i.rep.V
  have pos (i) : 0 < d i := by
    have h := fusionFPDim_rep_pos ℂ i
    rw [fusionFPDim_eq_finrank] at h
    exact_mod_cast h
  have sum : ∑ i, d i ^ 2 = Nat.card G := by
    have h := globalFPDim ℂ G
    rw [fusionGlobalFPDim_eq_sum] at h
    simp only [fusionFPDim_eq_finrank] at h
    exact_mod_cast h
  have lines := simple_line_count_mul_commutator G
  apply rank_from_squares d pos
  rcases data with ⟨g,c⟩|⟨g,c⟩
  · rw [g,c] at lines
    exact .inl ⟨by dsimp [d]; omega,sum.trans g⟩
  · rw [g,c] at lines
    exact .inr ⟨by dsimp [d]; omega,sum.trans g⟩

open scoped commutatorElement in
open DihedralGroup in
private lemma d10_commutator : commutator (DihedralGroup 5) = Dihedral.rotations 5 := by
  rw [commutator_def]
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro x _ y _
    cases x <;> cases y <;> simp only [commutatorElement_def,inv_r,inv_sr,
      r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,Dihedral.mem_rotations]
  · apply Subgroup.zpowers_le.mpr
    rw [show r (1:ZMod 5) = ⁅r (3:ZMod 5),sr 0⁆ by decide]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Four irreducibles for the dihedral group of order ten. -/
theorem repD10_rank : Nat.card (SimpleClass (FDRep ℂ (DihedralGroup 5))) = 4 := by
  apply rep_rank
  exact .inl ⟨DihedralGroup.nat_card.trans rfl,by rw [d10_commutator,Dihedral.card_rotations]⟩

/-- Four irreducibles for the alternating group on four letters. -/
theorem repA4_rank : Nat.card (SimpleClass (FDRep ℂ (alternatingGroup (Fin 4)))) = 4 := by
  have h : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  apply rep_rank
  exact .inr ⟨alternatingGroup.card_of_card_eq_four h,by
    rw [← alternatingGroup.kleinFour_eq_commutator h,
      alternatingGroup.kleinFour_card_of_card_eq_four h]⟩

end CatLib.RankFour
