/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:51:02 +08:00
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Possible totals for a class equation of length at most five

A term of size `m` consumes the unit fraction with denominator `D / m`.
We enumerate the denominators in increasing order. If `a / b` remains
and there are at most `n` terms, the next denominator cannot exceed
`n * b / a`. The recursion works with natural numbers throughout.
-/

@[expose] public section
namespace CatLib.RankFive.Integral
open Finset

/-- Upper envelope for class equations whose next denominator is at
least `lo`. The remaining part is `a / b` of the total. -/
def totals : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | n+1, a, b, lo =>
    (if a ∣ b ∧ lo ≤ b / a then [b / a] else []) ++
    (List.range ((n+1)*b/a + 1)).flatMap fun k =>
      if lo ≤ k ∧ b < a*k then
        (totals n (a*k - b) (b*k) k).filter fun D => D % k == 0
      else []

theorem mem_totals {I : Type*} [DecidableEq I] {D : ℕ} (f : I → ℕ)
    (good : ∀ i, 0 < f i ∧ f i ∣ D) {s : Finset I} {n a b lo : ℕ}
    (count : s.card ≤ n) (ha : 0 < a) (hb : 0 < b) (hlo : 0 < lo)
    (mass : a * D = b * ∑ i ∈ s, f i) (unit : ∃ i ∈ s, f i = 1)
    (lower : ∀ i ∈ s, lo * f i ≤ D) : D ∈ totals n a b lo := by
  induction n generalizing a b lo s with
  | zero =>
    obtain ⟨i,hi,_⟩ := unit
    exact False.elim (Nat.not_lt_of_ge count (card_pos.mpr ⟨i,hi⟩))
  | succ n ih =>
    obtain ⟨u,hu,one⟩ := unit
    unfold totals
    by_cases other : (s.erase u).Nonempty
    case neg =>
      have only : s = {u} := by
        ext i
        simp only [mem_singleton]
        exact ⟨fun hi => by_contra fun ne => other ⟨i, mem_erase.mpr ⟨ne,hi⟩⟩,
          fun e => e.symm ▸ hu⟩
      have small := lower u hu
      rw [one, mul_one] at small
      rw [only, sum_singleton, one, mul_one] at mass
      have eq : b / a = D := by rw [← mass, Nat.mul_div_cancel_left _ ha]
      refine List.mem_append.mpr (.inl ?_)
      rw [ite_eq_left ⟨⟨D,mass.symm⟩, eq.symm ▸ small⟩,eq]
      simp
    obtain ⟨i,hi,big⟩ := exists_max_image s f ⟨u,hu⟩
    obtain ⟨k,hk⟩ := (good i).2
    have fi := (good i).1
    have base : lo ≤ k := by
      have h := lower i hi
      rw [hk, mul_comm (f i)] at h
      exact Nat.le_of_mul_le_mul_right h fi
    have pos := hlo.trans_le base
    let t := s.erase i
    have unit' : ∃ j ∈ t, f j = 1 := by
      by_cases h : u = i
      · obtain ⟨j,hj⟩ := other
        rw [h] at hj
        have hj' := big j (mem_of_mem_erase hj)
        have hz := (good j).1
        rw [h] at one
        exact ⟨j,hj,by omega⟩
      exact ⟨u,mem_erase.mpr ⟨h,hu⟩,one⟩
    have bound : a*k ≤ (n+1)*b := by
      apply Nat.le_of_mul_le_mul_right _ fi
      calc
        a*k*f i = b * ∑ j ∈ s, f j := by rw [mul_assoc, mul_comm k, ← hk, mass]
        _ ≤ b * ∑ _ ∈ s, f i := Nat.mul_le_mul_left _ (sum_le_sum big)
        _ = s.card * b * f i := by rw [sum_const]; change b * (s.card * f i) = _; ring
        _ ≤ (n+1)*b*f i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ count)
    have rest : a*k * f i = b*f i + b * ∑ j ∈ t, f j := by
      rw [mul_assoc, mul_comm k, ← hk, mass, ← mul_add, add_comm, sum_erase_add _ _ hi]
    have strict : b < a*k := by
      obtain ⟨j,hj,eq⟩ := unit'
      have m := single_le_sum (s := t) (f := f) (fun i _ => Nat.zero_le _) hj
      rw [eq] at m
      have g := Nat.mul_pos hb m
      exact Nat.lt_of_mul_lt_mul_right (show b*f i < a*k*f i by omega)
    refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨k, ?_, ?_⟩))
    · exact List.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr
        (by rw [mul_comm]; exact bound)))
    rw [ite_eq_left ⟨base,strict⟩]
    apply List.mem_filter.mpr
    refine ⟨ih ?_ (Nat.sub_pos_of_lt strict) (Nat.mul_pos hb pos) pos ?_ unit' ?_,
      beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd ⟨f i, by rw [hk,mul_comm]⟩)⟩
    · rw [show t = s.erase i from rfl, card_erase_of_mem hi]
      omega
    · rw [hk, ← mul_assoc, Nat.sub_mul, rest, Nat.add_sub_cancel_left]
      ring
    · intro j hj
      rw [hk, mul_comm (f i)]
      exact Nat.mul_le_mul_left _ (big j (mem_of_mem_erase hj))

/-- All totals including one-term and repeated-term class equations. -/
def candidateTotals : List ℕ :=
  [1,2,3,4,5,6,8,9,10,12,14,15,16,18,20,21,24,28,30,36,40,42,45,48,
   54,60,70,72,78,84,90,96,100,110,120,126,140,156,168,180,216,220,240,
   294,312,336,342,420,600,630,924,1806]

set_option maxHeartbeats 1600000 in
private theorem totals_check : (totals 5 1 1 1).all candidateTotals.contains = true := by
  decide +kernel

theorem mem_of_class_equation {r n D : ℕ} (f : Fin n → ℕ) (hn : n ≤ r)
    (mass : D = ∑ i, f i) (unit : ∃ i, f i = 1)
    (good : ∀ i, 0 < f i ∧ f i ∣ D) : D ∈ totals r 1 1 1 := by
  refine mem_totals f good (s := univ) (by simpa) (by decide) (by decide) (by decide)
    (by simpa) (by simpa) ?_
  intro i _
  rw [one_mul, mass]
  exact single_le_sum (fun j _ => Nat.zero_le (f j)) (mem_univ _)

theorem possible_total {n D : ℕ} (f : Fin n → ℕ) (hn : n ≤ 5)
    (mass : D = ∑ i, f i) (unit : ∃ i, f i = 1)
    (good : ∀ i, 0 < f i ∧ f i ∣ D) : D ∈ candidateTotals := by
  have mem := mem_of_class_equation f hn mass unit good
  exact List.contains_iff_mem.mp (List.all_eq_true.mp totals_check D mem)

end CatLib.RankFive.Integral
