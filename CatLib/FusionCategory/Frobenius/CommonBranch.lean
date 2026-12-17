/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:01:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallLinearTests
public import Mathlib.Data.Finset.Max

/-! # Cutting away a mark unused by a family of intervals -/

@[expose] public section
namespace CatLib.Frobenius.Boundary

private theorem omit_mark {S : Finset ℕ} (size : 5 ≤ S.card) {p : ℕ} (hp : p ∈ S) :
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧
      (S.filter fun x => i ≤ x ∧ x ≤ j).card < S.card ∧
      (S.filter fun x => x ≤ i ∨ j ≤ x).card < S.card ∧
      ((∀ x ∈ S, x ≠ p → i ≤ x ∧ x ≤ j) ∨ (∀ x ∈ S, x ≠ p → x ≤ i ∨ j ≤ x)) := by
  let A := S.filter fun x => x < p
  let B := S.filter fun x => p < x
  by_cases both : A.Nonempty ∧ B.Nonempty
  · let i := A.max' both.1
    let j := B.min' both.2
    obtain ⟨hi,ip⟩ := Finset.mem_filter.mp (show i ∈ A from Finset.max'_mem _ _)
    obtain ⟨hj,pj⟩ := Finset.mem_filter.mp (show j ∈ B from Finset.min'_mem _ _)
    have cover (x) (hx : x ∈ S) (ne : x ≠ p) : x ≤ i ∨ j ≤ x := by
      rcases ne.lt_or_gt with h|h
      · exact .inl (Finset.le_max' A _ (Finset.mem_filter.mpr ⟨hx,h⟩))
      · exact .inr (Finset.min'_le B _ (Finset.mem_filter.mpr ⟨hx,h⟩))
    refine ⟨i,hi,j,hj,lt_trans ip pj,?_,?_,.inr cover⟩
    · have sub : (S.filter fun x => i ≤ x ∧ x ≤ j) ⊆ {i,p,j} := by
        intro x hx
        obtain ⟨hx,lo,up⟩ := Finset.mem_filter.mp hx
        simp only [Finset.mem_insert,Finset.mem_singleton]
        by_cases e : x = p
        · exact Or.inr (Or.inl e)
        have := cover x hx e
        omega
      have a := Finset.card_le_card sub
      have b := Finset.card_insert_le i ({p,j} : Finset ℕ)
      have c := Finset.card_insert_le p ({j} : Finset ℕ)
      rw [Finset.card_singleton] at c
      omega
    · apply Finset.card_lt_card
      exact ⟨Finset.filter_subset _ _,fun le => by
        have := (Finset.mem_filter.mp (le hp)).2
        omega⟩
  let T := S.erase p
  have sz : 4 ≤ T.card := by
    unfold T
    rw [Finset.card_erase_of_mem hp]
    omega
  have ne : T.Nonempty := Finset.card_pos.mp (by omega)
  let i := T.min' ne
  let j := T.max' ne
  have hi : i ∈ T := Finset.min'_mem _ _
  have hj : j ∈ T := Finset.max'_mem _ _
  have cover (x) (hx : x ∈ T) : i ≤ x ∧ x ≤ j :=
    ⟨Finset.min'_le T _ hx,Finset.le_max' T _ hx⟩
  have gap : ∃ x ∈ T, i < x ∧ x < j := by
    by_contra! h
    have sub : T ⊆ {i,j} := by
      intro x hx
      have := cover x hx
      specialize h x hx
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have a := Finset.card_le_card sub
    have b := Finset.card_insert_le i ({j} : Finset ℕ)
    rw [Finset.card_singleton] at b
    omega
  obtain ⟨x,hx,ix,xj⟩ := gap
  obtain ⟨ip,si⟩ := Finset.mem_erase.mp hi
  obtain ⟨jp,sj⟩ := Finset.mem_erase.mp hj
  refine ⟨i,si,j,sj,lt_trans ix xj,?_,?_,.inl fun y hy e =>
    cover y (Finset.mem_erase.mpr ⟨e,hy⟩)⟩
  · apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun le => both ?_⟩
    obtain ⟨l,u⟩ := (Finset.mem_filter.mp (le hp)).2
    exact ⟨⟨i,Finset.mem_filter.mpr ⟨si,by omega⟩⟩,⟨j,Finset.mem_filter.mpr ⟨sj,by omega⟩⟩⟩
  · apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun le => ?_⟩
    have := (Finset.mem_filter.mp (le (Finset.mem_erase.mp hx).2)).2
    omega

theorem common_branch {S : Finset ℕ} (size : 5 ≤ S.card) (E : Finset ℕ)
    (lt : E.card < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧
      (S.filter fun x => i ≤ x ∧ x ≤ j).card < S.card ∧
      (S.filter fun x => x ≤ i ∨ j ≤ x).card < S.card ∧
      ((∀ x ∈ S, x ∈ E → i ≤ x ∧ x ≤ j) ∨ (∀ x ∈ S, x ∈ E → x ≤ i ∨ j ≤ x)) := by
  obtain ⟨p,hp,np⟩ := Finset.not_subset.mp (mt Finset.card_le_card lt.not_ge)
  obtain ⟨i,hi,j,hj,ij,a,b,h⟩ := omit_mark size hp
  refine ⟨i,hi,j,hj,ij,a,b,?_⟩
  exact h.imp (fun f x hx he => f x hx (fun e => np (e ▸ he)))
    (fun f x hx he => f x hx (fun e => np (e ▸ he)))

end CatLib.Frobenius.Boundary
