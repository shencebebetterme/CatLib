/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:58:43 +08:00
-/
module

public import Mathlib.Order.PiLex
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Sign

/-! # A unitriangular minor for place permutations (Lemma 5.3)

The zero-based color of a position is the largest number of strictly
decreasing predecessors that can be placed before it. The corresponding
input and output words distinguish the retained permutation from every
earlier permutation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PlacePermutation
open Finset Equiv
open scoped Classical

variable {n d : ℕ}

def key (σ : Perm (Fin n)) : Lex (Fin n → Fin n) := toLex ⇑σ

theorem key_injective : Function.Injective (key (n := n)) :=
  fun _ _ h => Equiv.ext (congrFun (congrArg ofLex h))

def Retained (d : ℕ) (σ : Perm (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), StrictAntiOn σ s → s.card ≤ d

private def before (σ : Perm (Fin n)) (i : Fin n) (s : Finset (Fin n)) : Prop :=
  StrictAntiOn σ s ∧ ∀ j ∈ s, j < i ∧ σ i < σ j

private lemma before.insert {σ : Perm (Fin n)} {i : Fin n} {s : Finset (Fin n)}
    (h : before σ i s) : StrictAntiOn σ (insert i s : Finset (Fin n)) := by
  intro j hj' l hl' hjl
  rcases mem_insert.mp hj' with rfl | hj
  · rcases mem_insert.mp hl' with rfl | hl
    · exact (lt_irrefl _ hjl).elim
    · exact (h.2 _ hl).1.not_ge hjl.le |>.elim
  rcases mem_insert.mp hl' with rfl | hl
  · exact (h.2 _ hj).2
  exact h.1 hj hl hjl

private lemma before.miss {σ : Perm (Fin n)} {i : Fin n} {s : Finset (Fin n)}
    (h : before σ i s) : i ∉ s := fun hi => lt_irrefl _ (h.2 i hi).1

theorem coloring {σ : Perm (Fin n)} (hσ : Retained d σ) :
    ∃ c : Fin n → Fin d, ∀ i j, i < j → c i = c j → σ i < σ j := by
  have h (i : Fin n) : ∃ s, before σ i s ∧ ∀ t, before σ i t → t.card ≤ s.card := by
    let S := univ.powerset.filter (before σ i)
    have hm (s) : s ∈ S ↔ before σ i s := by simp [S]
    have h0 : ∅ ∈ S := (hm _).mpr ⟨by simp [StrictAntiOn], by simp⟩
    obtain ⟨s, hs, he⟩ := S.exists_max_image card ⟨_, h0⟩
    exact ⟨s, (hm _).mp hs, fun t ht => he t ((hm _).mpr ht)⟩
  choose s hs hmax using h
  refine ⟨fun i => ⟨(s i).card, ?_⟩, ?_⟩
  · have he := hσ _ (hs i).insert
    rw [card_insert_of_notMem (hs i).miss] at he
    exact he
  · intro i j hij hc
    have he : (s i).card = (s j).card := congrArg Fin.val hc
    by_contra! hji
    have hj := hji.lt_of_ne (σ.injective.ne hij.ne')
    have ht : before σ j (insert i (s i)) := by
      refine ⟨(hs i).insert, fun k hk => ?_⟩
      rcases mem_insert.mp hk with rfl | hk
      · exact ⟨hij, hj⟩
      · exact ⟨((hs i).2 k hk).1.trans hij, hj.trans ((hs i).2 k hk).2⟩
    have hm := hmax j _ ht
    rw [card_insert_of_notMem (hs i).miss, he] at hm
    exact Nat.not_succ_le_self _ hm

/-- The entry in row `b` and column `c` is nonzero only at or after `σ`. -/
theorem pivot {σ : Perm (Fin n)} (hσ : Retained d σ) :
    ∃ b c : Fin n → Fin d, b ∘ σ = c ∧
      ∀ τ : Perm (Fin n), b ∘ τ = c → key σ ≤ key τ := by
  obtain ⟨c, hc⟩ := coloring hσ
  refine ⟨c ∘ σ.symm, c, by ext; simp, fun τ ht => le_of_not_gt ?_⟩
  rintro ⟨i, he, hi⟩
  change τ i < σ i at hi
  let j := σ.symm (τ i)
  have hj : σ j = τ i := σ.apply_symm_apply _
  have hc' : c j = c i := congrFun ht i
  rcases lt_trichotomy j i with h | h | h
  · have ht' : τ j = τ i := (he j h).trans hj
    exact h.ne (τ.injective ht')
  · rw [h] at hj
    exact hi.ne hj.symm
  · have hh := hc _ _ h hc'.symm
    rw [hj] at hh
    exact hi.not_ge hh.le

/-- Any nontrivial permutation supported on a decreasing subsequence
strictly lowers the lexicographic key. -/
theorem earlier {σ τ : Perm (Fin n)} {s : Finset (Fin n)} (h : StrictAntiOn σ s)
    (ht : ∀ i ∉ s, τ i = i) (hne : τ ≠ 1) : key (σ * τ) < key σ := by
  let t := univ.filter (fun i => τ i ≠ i)
  have hm (j) : j ∈ t ↔ τ j ≠ j := by simp [t]
  have hne' : t.Nonempty := by
    by_contra hem
    exact hne (Equiv.ext fun i => by
      change τ i = i
      by_contra hi
      exact hem ⟨i, (hm i).mpr hi⟩)
  let i := t.min' hne'
  have hi := (hm i).mp (min'_mem t hne')
  have hj := τ.injective.ne hi
  have hs {j} (he : τ j ≠ j) : j ∈ s := by
    by_contra hn
    exact he (ht j hn)
  refine ⟨i, fun j hj' => ?_, h (hs hi) (hs hj) (lt_of_le_of_ne
    (min'_le t _ ((hm _).mpr hj)) hi.symm)⟩
  change σ (τ j) = σ j
  exact congrArg σ (by
    by_contra hn
    exact hj'.not_ge (min'_le t _ ((hm j).mpr hn)))

end CatLib.Frobenius.PlacePermutation
