/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:40:22 +08:00
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Comparing valuations above a fixed ground field

An algebraic element has some positive power of the same value as a
ground-field scalar. This forces distinct extensions to be incomparable.
To separate finitely many extensions at once, combine two witnesses as
`x + y^n`, choosing the exponent to avoid equal values at every place
where the second witness is large.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open Finset Polynomial Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {E F : Type*} [Field E] [Field F]

section Algebraic
variable [Algebra E F]

theorem value_power {x : F} (hx : IsAlgebraic E x) (hx0 : x ≠ 0) (V : ValuationSubring F) :
    ∃ (m : ℕ) (a : E), 0 < m ∧ V.valuation (x ^ m) = V.valuation (algebraMap E F a) := by
  obtain ⟨p, hp, he⟩ := hx
  let t (i : ℕ) := algebraMap E F (p.coeff i) * x ^ i
  have hsum : ∑ i ∈ p.support, t i = 0 := by
    rw [aeval_def, eval₂_eq_sum] at he
    exact he
  have ht (i : ℕ) (hi : i ∈ p.support) : V.valuation (t i) ≠ 0 :=
    V.valuation.ne_zero_iff.mpr (mul_ne_zero
      ((map_eq_zero_iff _ (algebraMap E F).injective).not.mpr (mem_support_iff.mp hi))
      (pow_ne_zero _ hx0))
  obtain ⟨i, hi, hm⟩ := p.support.exists_max_image (fun i => V.valuation (t i))
    (support_nonempty.mpr hp)
  have hh : ∃ j ∈ p.support, j ≠ i ∧ V.valuation (t j) = V.valuation (t i) := by
    by_contra! hn
    have h := V.valuation.map_sum_eq_of_lt (f := t) hi fun j hj => by
      obtain ⟨hj, hji⟩ := mem_sdiff.mp hj
      exact (hm j hj).lt_of_ne (hn j hj (by simpa using hji))
    rw [hsum, map_zero] at h
    exact ht i hi h.symm
  obtain ⟨j, hj, hji, h⟩ := hh
  suffices ∀ i j, i ∈ p.support → j ∈ p.support → i < j →
      V.valuation (t i) = V.valuation (t j) →
        ∃ (m : ℕ) (a : E), 0 < m ∧ V.valuation (x ^ m) = V.valuation (algebraMap E F a) by
    rcases hji.lt_or_gt with hi' | hi'
    · exact this j i hj hi hi' h
    · exact this i j hi hj hi' h.symm
  intro i j hi hj hij heq
  refine ⟨j-i, p.coeff i / p.coeff j, Nat.sub_pos_of_lt hij, ?_⟩
  have hz := V.valuation.ne_zero_iff.mpr (show algebraMap E F (p.coeff j) ≠ 0 from
    (map_eq_zero_iff _ (algebraMap E F).injective).not.mpr (mem_support_iff.mp hj))
  rw [map_div₀, map_div₀, eq_div_iff hz]
  apply mul_right_cancel₀ (V.valuation.ne_zero_iff.mpr (pow_ne_zero i hx0))
  rw [mul_right_comm, ← map_mul, ← pow_add, Nat.sub_add_cancel hij.le, mul_comm,
    ← map_mul, ← map_mul]
  exact heq.symm

theorem incomparable [Algebra.IsAlgebraic E F] {V W : ValuationSubring F}
    (h : ∀ c : E, algebraMap E F c ∈ V ↔ algebraMap E F c ∈ W)
    (hle : V ≤ W) : V = W := by
  refine le_antisymm hle fun x hx => ?_
  by_contra hn
  have hx0 : x ≠ 0 := by rintro rfl; exact hn V.zero_mem
  obtain ⟨m, a, hm, ha⟩ := value_power (Algebra.IsAlgebraic.isAlgebraic (R := E) x) hx0 V
  obtain ⟨u, hu⟩ := (V.valuation_eq_iff _ _).mp ha.symm
  have hw : algebraMap E F a ∈ W := hu ▸ W.toSubring.mul_mem
    (hle u.val.property) (W.toSubring.pow_mem hx m)
  have hv := (V.valuation_le_one_iff _).mpr ((h a).mpr hw)
  rw [← ha, map_pow] at hv
  exact hv.not_gt (one_lt_pow₀ (lt_of_not_ge (mt (V.valuation_le_one_iff _).mp hn)) hm.ne')

end Algebraic

private theorem separate_pair (W : ValuationSubring F) (x y : F)
    (h : x ∉ W ∨ y ∉ W) : ∀ᶠ n : ℕ in atTop, x + y ^ n ∉ W := by
  have hx : 1 < W.valuation x ∨ 1 < W.valuation y := by
    rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, not_le, not_le] at h
    exact h
  by_cases hy : 1 < W.valuation y
  · have he : ∀ᶠ n : ℕ in atTop, W.valuation x ≠ W.valuation y ^ n := by
      by_cases hh : ∃ m : ℕ, W.valuation x = W.valuation y ^ m
      · obtain ⟨m, hm⟩ := hh
        exact (eventually_gt_atTop m).mono fun n hn =>
          hm.trans_ne ((pow_right_strictMono₀ hy).injective.ne hn.ne)
      · exact Eventually.of_forall (not_exists.mp hh)
    filter_upwards [he, eventually_gt_atTop 0] with n hn h0
    rw [← W.valuation_le_one_iff, W.valuation.map_add_of_distinct_val (by rwa [map_pow]),
      map_pow]
    exact (lt_max_of_lt_right (one_lt_pow₀ hy h0.ne')).not_ge
  · have h := hx.resolve_right hy
    refine Eventually.of_forall fun n => ?_
    have hle : W.valuation (y ^ n) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ zero_le (le_of_not_gt hy)
    rw [← W.valuation_le_one_iff, W.valuation.map_add_eq_of_lt_left (hle.trans_lt h)]
    exact h.not_ge

theorem simultaneous {ι : Type*} (V : ValuationSubring F) (W : ι → ValuationSubring F)
    (s : Finset ι) (h : ∀ i ∈ s, ¬ V ≤ W i) :
    ∃ x ∈ V, ∀ i ∈ s, x ∉ W i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, V.zero_mem, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx, hs⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨y, hy, hi'⟩ := Set.not_subset.mp (show ¬(V : Set F) ⊆ W i from h i (mem_insert_self ..))
    have he : ∀ᶠ n : ℕ in atTop, ∀ j ∈ insert i s, x + y ^ n ∉ W j := by
      rw [eventually_all_finset]
      intro j hj
      apply separate_pair
      rcases mem_insert.mp hj with rfl | hj
      · exact Or.inr hi'
      · exact Or.inl (hs j hj)
    obtain ⟨n, hn⟩ := he.exists
    exact ⟨_, V.toSubring.add_mem hx (V.toSubring.pow_mem hy n), hn⟩

end CatLib.Frobenius.ValuedDescent
