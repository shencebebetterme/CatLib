/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:21:02 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicLayer

/-! # Sparse expansions over smaller cyclotomic rings

When the prime is new, subtract a single coefficient from every entry.
This leaves the sum unchanged and gives at most twice the mean square
many nonzero entries. Their distances to the zero entries give a second,
sharper bound on their total mean square.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 900000
variable {N m p : ℕ} {w x : ℂ}

namespace Sample
variable (A : Sample N)

structure Expansion (m p : ℕ) (x : ℂ) where
  w : ℂ
  root : IsOfFinOrder w
  a : Fin p → ℂ
  mem : ∀ i, a i ∈ R m
  eq : x = eval w a
  bound : (∑ i, A.mass (a i)) ≤ 2 * A.mass x
  sharp : p ∣ m ∨
    (p - ((univ.filter fun i => a i ≠ 0).card : ℝ)) * (∑ i, A.mass (a i)) ≤ (p - 1 : ℝ) * A.mass x
  exact_of_dvd : p ∣ m → (∑ i, A.mass (a i)) = A.mass x

private theorem zeros (a : Fin p → ℂ) :
    2 * (p - ((univ.filter fun i => a i ≠ 0).card : ℝ)) * (∑ i, A.mass (a i)) ≤
      ∑ i, ∑ j, A.mass (a i - a j) := by
  let S := univ.filter fun i => a i ≠ 0
  have eq : ∑ i ∈ S, A.mass (a i) = ∑ i, A.mass (a i) := by
    refine sum_subset (filter_subset _ _) fun i _ hi => ?_
    have z : a i = 0 := by simpa [S] using hi
    simp [z, mass]
  have zero (i) (hi : i ∈ Sᶜ) : a i = 0 := by simpa [S] using hi
  have neg (z : ℂ) : A.mass (-z) = A.mass z := by simp [mass]
  have right (i) : (Sᶜ.card : ℝ) * A.mass (a i) ≤ ∑ j, A.mass (a i - a j) := by
    have e : ∑ j ∈ Sᶜ, A.mass (a i - a j) = (Sᶜ.card : ℝ) * A.mass (a i) := by
      rw [sum_congr rfl (fun j hj => by rw [zero j hj, sub_zero] :
        ∀ j ∈ Sᶜ, A.mass (a i - a j) = A.mass (a i)), sum_const, nsmul_eq_mul]
    rw [← e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => A.mass_nonneg _)
  have left (i) (hi : i ∈ Sᶜ) : ∑ j, A.mass (a i - a j) = ∑ j, A.mass (a j) := by
    simp only [zero i hi, zero_sub, neg]
  have card : (Sᶜ.card : ℝ) = p - (S.card : ℝ) := by
    rw [card_compl, Nat.cast_sub (card_le_univ S), Fintype.card_fin]
  rw [← sum_add_sum_compl S (fun i => ∑ j, A.mass (a i - a j)), sum_congr (s₁ := Sᶜ) rfl left,
    sum_const, nsmul_eq_mul, ← card, two_mul, add_mul]
  exact add_le_add_left (by rw [← eq, mul_sum]; exact sum_le_sum fun i _ => right i) _

theorem primitive {k : ℕ} (hk : k ≠ 0) : ∃ z : ℂ, IsPrimitiveRoot z k :=
  ⟨_, Complex.isPrimitiveRoot_exp k hk⟩

theorem expansion (hm : 0 < m) (hp : p.Prime) (dv : m * p ∣ N)
    (hx : x ∈ R (m * p)) : Nonempty (A.Expansion m p x) := by
  by_cases hd : p ∣ m
  · obtain ⟨u, hu⟩ := primitive (Nat.mul_pos hm hp.pos).ne'
    obtain ⟨a, ha, eq⟩ := expand hm hp.pos (hu.pow (Nat.mul_pos hm hp.pos) rfl) hx
    have e := (A.repeated hm hp dv ha hd hu).symm.trans (congrArg A.mass eq.symm)
    exact ⟨u, hu.isOfFinOrder (Nat.mul_pos hm hp.pos).ne', a, ha, eq,
      by rw [e]; linarith [A.mass_nonneg x], .inl hd, fun _ => e⟩
  obtain ⟨u, hu⟩ := primitive hp.ne_zero
  obtain ⟨a, ha, eq⟩ := expand hm hp.pos (hu.pow_of_coprime m (hp.coprime_iff_not_dvd.mpr hd).symm) hx
  have e := A.fresh hm hp dv ha hd hu
  rw [← eq] at e
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨j, _, small⟩ := exists_le_of_sum_le (univ_nonempty (α := Fin p))
    (f := fun i => ∑ j, A.mass (a i - a j)) (g := fun _ => 2 * A.mass x)
    (by rw [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith [A.mass_nonneg x])
  let b (i) := a i - a j
  have hb (i) : b i ∈ R m := sub_mem (ha i) (ha j)
  have eb : x = eval u b := by
    have z : ∑ i : Fin p, u ^ i.val = 0 := by
      rw [← sum_range (fun i => u ^ i)]
      apply mul_right_cancel₀ (sub_ne_zero.mpr (hu.ne_one hp.one_lt))
      rw [geom_sum_mul, hu.pow_eq_one, sub_self, zero_mul]
    rw [eq, eval, eval]
    simp only [b, mul_sub, sum_sub_distrib, ← sum_mul, z, zero_mul, sub_zero]
  refine ⟨u, hu.isOfFinOrder hp.ne_zero, b, hb, eb, ?_, .inr ?_, fun d => (hd d).elim⟩
  · refine le_trans (sum_le_sum fun i _ => le_of_eq ?_) small
    rw [show b i = -(a j - a i) by simp [b]]
    simp only [mass, map_neg, norm_neg]
  have h := A.zeros b
  rw [A.fresh hm hp dv hb hd hu, ← eb] at h
  linarith

namespace Expansion
variable {A} (E : A.Expansion m p x)

def support := univ.filter fun i => E.a i ≠ 0

theorem card_le (dv : m ∣ N) : (E.support.card : ℝ) ≤ ∑ i, A.mass (E.a i) := by
  calc
    _ = ∑ _i ∈ E.support, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ E.support, A.mass (E.a i) := sum_le_sum fun i hi =>
      A.one_le_mass (ring_mono dv (E.mem i)) (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => A.mass_nonneg _

theorem entry_le (dv : m ∣ N) {i : Fin p} (hi : i ∈ E.support) :
    A.mass (E.a i) + (E.support.card - 1 : ℝ) ≤ ∑ j, A.mass (E.a j) := by
  have h : ((E.support.erase i).card : ℝ) ≤ ∑ j ∈ E.support.erase i, A.mass (E.a j) := by
    simpa using sum_le_sum (s := E.support.erase i) (f := fun _ => (1 : ℝ))
      (fun j hj => A.one_le_mass (ring_mono dv (E.mem j))
        (mem_filter.mp (mem_of_mem_erase hj)).2)
  rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨_, hi⟩), Nat.cast_one] at h
  refine (add_le_add_right h _).trans ?_
  rw [add_sum_erase _ (fun j => A.mass (E.a j)) hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => A.mass_nonneg _

/-- At a repeated prime or a sufficiently large new prime, a genuine
split decreases twice the mean square by at least one in every branch. -/
theorem decrease (dv : m ∣ N) (t : ℕ) (ht : 2 * A.mass x ≤ t)
    (large : p ∣ m ∨ t * (t + 1) < p)
    (split : 1 < E.support.card) {i : Fin p} (hi : i ∈ E.support) :
    2 * A.mass (E.a i) + 1 ≤ t := by
  have s : (2 : ℝ) ≤ E.support.card := by exact_mod_cast split
  have le := E.entry_le dv hi
  have card := (E.card_le dv).trans (E.bound.trans ht)
  rcases large with hd | big
  · rw [E.exact_of_dvd hd] at le
    linarith
  rcases E.sharp with hd | h
  · rw [E.exact_of_dvd hd] at le
    linarith
  change (p - (E.support.card : ℝ)) * _ ≤ _ at h
  have b : (t : ℝ) * (t + 1) < p := by exact_mod_cast big
  have pp : (1 : ℝ) ≤ p := by nlinarith
  have pos : (0 : ℝ) < p - (E.support.card : ℝ) := by nlinarith
  by_contra! bad
  have bigger := mul_lt_mul_of_pos_left (show (t : ℝ) + 1 < 2 * ∑ j, A.mass (E.a j) by
    linarith) pos
  nlinarith only [b, bigger, h, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr pp),
    mul_le_mul_of_nonneg_right card (show (0 : ℝ) ≤ t + 1 by positivity), Nat.cast_nonneg (α := ℝ) t]

end Expansion
end Sample
end CatLib.CyclotomicMean
