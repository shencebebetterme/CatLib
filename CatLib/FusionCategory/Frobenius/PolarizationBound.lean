/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:53:35 +08:00
-/
module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.NNReal.Basic

/-! # The cost of polarization at a finite place (Lemma 5.3)

One factor of a binomial coefficient per coordinate suffices. The logarithmic
loss in the exponent of the residue characteristic disappears on taking powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Polarization
open Finset
open scoped NNReal

theorem multinomial_bound {ι : Type*} (p : ℕ) (s : Finset ι) (a : ι → ℕ) :
    (Nat.multinomial s a).factorization p ≤ s.card * Nat.log p (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Nat.multinomial_insert hi, sum_insert hi, card_insert_of_notMem hi,
        Nat.factorization_mul (Nat.choose_pos (Nat.le_add_right _ _)).ne' (Nat.multinomial_pos _ _).ne',
        Finsupp.add_apply, Nat.succ_mul, add_comm]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right
      (Nat.le_add_left _ _)))) Nat.factorization_choose_le_log

variable {K : Type*} [Field K] {w : AbsoluteValue K ℝ≥0} {p : ℕ}

theorem coprime_unit (hw : IsNonarchimedean w) (hwp : w p < 1) {r : ℕ}
    (h : p.Coprime r) : w r = 1 := by
  have hz : w 0 ≤ w 1 := by simp
  have hneg (x : K) : w (-x) = w x := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp ?_
    rw [← map_pow, ← map_pow, neg_sq]
  have hi (n : ℤ) : w n ≤ 1 := hw.apply_intCast_le_one hz (map_one w) hneg
  refine le_antisymm (hw.apply_natCast_le_one hz (map_one w)) (le_of_not_gt fun hr => ?_)
  have eq := congrArg (Int.cast (R := K)) (Nat.gcd_eq_gcd_ab p r)
  rw [h.gcd_eq_one] at eq
  push_cast at eq
  have hsum := hw ((p : K) * p.gcdA r) ((r : K) * p.gcdB r)
  rw [← eq, map_one, map_mul, map_mul] at hsum
  exact hsum.not_gt (max_lt ((mul_le_of_le_one_right' (hi _)).trans_lt hwp)
    ((mul_le_of_le_one_right' (hi _)).trans_lt hr))

theorem nat_value (hw : IsNonarchimedean w) (hp : p.Prime) (hwp : w p < 1)
    {n : ℕ} (hn : n ≠ 0) : w n = w p ^ n.factorization p := by
  have eq := congrArg (fun t : ℕ => w (t : K)) (Nat.ordProj_mul_ordCompl_eq_self n p)
  rw [← eq, Nat.cast_mul, map_mul, coprime_unit hw hwp (Nat.coprime_ordCompl hp hn), mul_one,
    Nat.cast_pow, map_pow]

variable [CharZero K]

theorem clear_multinomial {ι : Type*} (hw : IsNonarchimedean w) (hp : p.Prime)
    (hwp : w p < 1) (s : Finset ι) (a : ι → ℕ) {c : K} (hc : w c ≤ 1) :
    w ((p : K) ^ (s.card * Nat.log p (∑ i ∈ s, a i)) * (c / Nat.multinomial s a)) ≤ 1 := by
  have hn := (Nat.multinomial_pos s a).ne'
  rw [← mul_div_assoc, map_div₀, div_le_iff₀ (w.pos (Nat.cast_ne_zero.mpr hn)), one_mul,
    map_mul, map_pow, nat_value hw hp hwp hn]
  exact (mul_le_of_le_one_right' hc).trans <| pow_le_pow_of_le_one
    (by positivity) hwp.le (multinomial_bound _ _ _)

theorem of_log_loss (hp : p.Prime) (q : ℕ) {e : ℕ} (he : 0 < e) {x : K}
    (h : ∀ m : ℕ, 0 < m → w ((p : K) ^ (q * Nat.log p (m * e)) * x ^ m) ≤ 1) :
    w x ≤ 1 := by
  by_contra! hx
  have hx' : (1 : ℝ) < w x := by exact_mod_cast hx
  have ha : (0 : ℝ) < w p := by exact_mod_cast w.pos (Nat.cast_ne_zero.mpr hp.ne_zero)
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt ((w p : ℝ) ^ q)⁻¹
    (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one L
    (by positivity : (0 : ℝ) ≤ (w x : ℝ)⁻¹) (inv_lt_one_of_one_lt₀ hx')
  obtain ⟨m, hm, hm'⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ((e : ℝ) ^ L)⁻¹ by positivity)))).exists
  have h1 := h m hm
  rw [map_mul, map_pow, map_pow, pow_mul] at h1
  have h2 : ((w p : ℝ) ^ q) ^ Nat.log p (m * e) * (w x : ℝ) ^ m ≤ 1 := by
    exact_mod_cast h1
  have h3 : (p : ℝ) ^ Nat.log p (m * e) ≤ (m : ℝ) * e := by
    exact_mod_cast Nat.pow_log_le_self p (Nat.mul_pos hm he).ne'
  have h4 : (w x : ℝ) ^ m ≤ ((m : ℝ) * e) ^ L := calc
    _ ≤ (((w p : ℝ) ^ q)⁻¹) ^ Nat.log p (m * e) := by
      rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_comm]
      exact h2
    _ ≤ ((p : ℝ) ^ L) ^ Nat.log p (m * e) := pow_le_pow_left₀ (by positivity) hL.le _
    _ ≤ _ := by
      rw [← pow_mul, mul_comm L, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h3 _
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), ← div_eq_inv_mul,
    lt_div_iff₀ (by positivity), ← mul_pow] at hm'
  exact h4.not_gt hm'

end CatLib.Frobenius.Polarization
