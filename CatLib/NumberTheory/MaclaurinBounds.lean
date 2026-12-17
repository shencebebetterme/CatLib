/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:36:24 +08:00
-/
module

public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Order.BigOperators.Ring.Multiset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Trace bounds for elementary symmetric functions

Replacing two entries on opposite sides of their common mean by that mean and
the remaining part of their sum increases their product. It therefore increases
every elementary symmetric function of nonnegative entries. Removing the new
mean entry gives a finite induction on the number of entries. -/

@[expose] public section
namespace CatLib

open Multiset
theorem esymm_cons_succ {R : Type*} [CommSemiring R] (x : R) (s : Multiset R) (k : ℕ) :
    (x ::ₘ s).esymm (k+1) = s.esymm (k+1) + x * s.esymm k := by
  simp [Multiset.esymm, Multiset.sum_map_mul_left]

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem esymm_nonneg (s : Multiset R) (hs : ∀ x ∈ s, 0 ≤ x) (k : ℕ) : 0 ≤ s.esymm k := by
  unfold Multiset.esymm
  apply Multiset.sum_nonneg
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hz
  exact Multiset.prod_nonneg fun x hx => hs x ((Multiset.subset_of_le (mem_powersetCard.mp ht).1) hx)

/-- One balancing step extracts an entry equal to the mean and preserves the mean
of the remaining entries. -/
private theorem extract_mean (x μ : R) (s : Multiset R)
    (nonneg : ∀ z ∈ x ::ₘ s, 0 ≤ z) (sum : x + s.sum = (s.card + 1 : R) * μ) :
    ∃ t : Multiset R, t.card = s.card ∧ t.sum = s.card * μ ∧
      (∀ z ∈ t, 0 ≤ z) ∧ ∀ k, (x ::ₘ s).esymm k ≤ (μ ::ₘ t).esymm k := by
  by_cases eq : x = μ
  · subst x
    exact ⟨s, rfl, by linarith, fun z hz => nonneg _ (mem_cons_of_mem hz), fun _ => le_rfl⟩
  obtain ⟨y, hy, product, remainder⟩ :
      ∃ y ∈ s, x*y ≤ μ*(x+y-μ) ∧ 0 ≤ x+y-μ := by
    rcases lt_or_gt_of_ne eq with lt | gt
    · obtain ⟨y, hy, ge⟩ : ∃ y ∈ s, μ ≤ y := by
        by_contra! small
        have le := s.sum_le_card_nsmul μ (fun z hz => (small z hz).le)
        rw [nsmul_eq_mul] at le
        nlinarith
      refine ⟨y, hy, ?_, ?_⟩
      · nlinarith [mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr ge)]
      · linarith [nonneg x (mem_cons_self ..)]
    · obtain ⟨y, hy, le⟩ : ∃ y ∈ s, y ≤ μ := by
        by_contra! large
        have ge := Multiset.card_nsmul_le_sum (fun z hz => (large z hz).le)
        rw [nsmul_eq_mul] at ge
        nlinarith
      refine ⟨y, hy, ?_, ?_⟩
      · nlinarith [mul_nonneg (sub_nonneg.mpr gt.le) (sub_nonneg.mpr le)]
      · linarith [nonneg y (mem_cons_of_mem hy)]
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hy
  have nonneg_u (z) (hz : z ∈ u) := nonneg z (mem_cons_of_mem (mem_cons_of_mem hz))
  refine ⟨(x+y-μ) ::ₘ u, by simp, ?_, ?_, ?_⟩
  · simp only [sum_cons, card_cons, Nat.cast_add, Nat.cast_one] at sum ⊢
    linarith
  · intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · exact remainder
    · exact nonneg_u _ hz
  · intro k
    match k with
    | 0 => simp
    | 1 => simp only [esymm_cons_succ, esymm_zero, mul_one]; linarith
    | k+2 =>
      simp only [esymm_cons_succ]
      nlinarith only [mul_le_mul_of_nonneg_right product (esymm_nonneg u nonneg_u k)]

/-- Maclaurin's upper bound from the arithmetic mean for all elementary
symmetric functions of a finite multiset of nonnegative entries. -/
theorem esymm_le_choose_mul_mean_pow (s : Multiset R) (hs : ∀ x ∈ s, 0 ≤ x) (k : ℕ) :
    s.esymm k ≤ (s.card.choose k : R) * (s.sum / s.card) ^ k := by
  suffices aux : ∀ (n : ℕ) (μ : R) (s : Multiset R), s.card = n → 0 ≤ μ →
      (∀ x ∈ s, 0 ≤ x) → s.sum = n * μ → ∀ k, s.esymm k ≤ (n.choose k : R) * μ^k by
    apply aux s.card _ s rfl (div_nonneg (Multiset.sum_nonneg hs) (Nat.cast_nonneg _)) hs
    by_cases h : s.card = 0
    · have e := Multiset.card_eq_zero.mp h
      simp [e]
    · rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)]
  intro n
  induction n with
  | zero =>
    intro μ s card _ _ _ k
    have eq := Multiset.card_eq_zero.mp card
    subst s
    cases k with
    | zero => simp
    | succ k => rw [Multiset.esymm_of_card_lt (by simp)]
                simp
  | succ n ih =>
    intro μ s card pos nonneg sum k
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [card_cons] at card
    have cs : s.card = n := by omega
    obtain ⟨t, ct, trace, ht, compare⟩ := extract_mean x μ s nonneg (by
      simpa only [sum_cons, cs, Nat.cast_succ] using sum)
    have smaller := ih μ t (ct.trans cs) pos ht (cs ▸ trace)
    apply (compare k).trans
    cases k with
    | zero => simp
    | succ k =>
      rw [esymm_cons_succ, Nat.choose_succ_succ', Nat.cast_add]
      refine (add_le_add (smaller (k+1)) (mul_le_mul_of_nonneg_left (smaller k) pos)).trans_eq ?_
      rw [pow_succ]
      ring

/-- A split monic polynomial with nonnegative roots has coefficient magnitudes
bounded by the binomial coefficients times powers of the arithmetic mean of its roots. -/
theorem abs_coeff_le_choose_mul_mean_pow {p : Polynomial R} (monic : p.Monic) (split : p.Splits)
    (nonneg : ∀ x ∈ p.roots, 0 ≤ x) (k : ℕ) (hk : k ≤ p.natDegree) :
    |p.coeff (p.natDegree-k)| ≤ (p.natDegree.choose k : R) * (-p.nextCoeff / p.natDegree)^k := by
  have card := Polynomial.splits_iff_card_roots.mp split
  have trace : -p.nextCoeff = p.roots.sum := by
    simp [split.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff, monic.leadingCoeff]
  rw [trace]
  rw [Polynomial.coeff_eq_esymm_roots_of_splits split (Nat.sub_le ..), Nat.sub_sub_self hk,
    monic.leadingCoeff, one_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (esymm_nonneg _ nonneg _)]
  simpa only [card] using esymm_le_choose_mul_mean_pow p.roots nonneg k

end CatLib
