/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:44:27 +08:00
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.Basic

/-! # Realizing finite comparisons in a divisible value group

A positive radius in a larger ordered group can be replaced by a value
in the base while preserving finitely many order comparisons. Divisibility
converts comparisons of monomials in the radius to single thresholds.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation E Γ) [IsAlgClosed E]

def Same (r t c : Γ) : Prop := (r < c ↔ t < c) ∧ (c < r ↔ c < t)

theorem Same.le {r t c : Γ} (h : Same r t c) : r ≤ c ↔ t ≤ c :=
  by rw [← not_lt, ← not_lt, h.2]

private theorem between_values {u : E} (hu : 1 < v u) {a b : E} (h : v a < v b) :
    ∃ t : E, v a < v t ∧ v t < v b := by
  have hb : 0 < v b := zero_le.trans_lt h
  by_cases ha : v a = 0
  · refine ⟨b/u, ?_⟩
    rw [map_div₀, ha]
    exact ⟨div_pos hb (zero_lt_one.trans hu), (div_lt_iff₀ (zero_lt_one.trans hu)).mpr (lt_mul_of_one_lt_right hb hu)⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (a*b) (by decide : 0 < 2)
  refine ⟨t, ?_⟩
  rw [← sq_lt_sq₀ zero_le zero_le, ← sq_lt_sq₀ (show 0 ≤ v t from zero_le) zero_le,
    ← map_pow v t, ht, map_mul, sq, sq]
  exact ⟨mul_lt_mul_of_pos_left h (lt_of_le_of_ne zero_le (Ne.symm ha)),
    mul_lt_mul_of_pos_right h hb⟩

theorem realize_cut {u : E} (hu : 1 < v u) {r : Γ} (hr : 0 < r) (s : Finset E) :
    ∃ t : E, 0 < v t ∧ ∀ c ∈ s, Same r (v t) (v c) := by
  by_cases he : ∃ c : E, v c = r
  · obtain ⟨t, rfl⟩ := he
    exact ⟨t, hr, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  have hn (c) : v c ≠ r := fun h => he ⟨c, h⟩
  let lo := (insert 0 s).filter fun c => v c < r
  let up := s.filter fun c => r < v c
  obtain ⟨a, ha, hmax⟩ := lo.exists_max_image v
    ⟨0, mem_filter.mpr ⟨mem_insert_self .., by simpa using hr⟩⟩
  have ht : ∃ t : E, v a < v t ∧ ∀ c ∈ up, v t < v c := by
    rcases up.eq_empty_or_nonempty with h | h
    · by_cases hz : v a = 0
      · exact ⟨1, by simp [hz], by simp [h]⟩
      refine ⟨a*u, ?_, by simp [h]⟩
      rw [map_mul]
      exact lt_mul_of_one_lt_right (lt_of_le_of_ne zero_le (Ne.symm hz)) hu
    obtain ⟨b, hb, hmin⟩ := up.exists_min_image v h
    obtain ⟨t, ht, ht'⟩ := between_values v hu
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2)
    exact ⟨t, ht, fun c hc => ht'.trans_le (hmin c hc)⟩
  obtain ⟨t, ht, ht'⟩ := ht
  refine ⟨t, zero_le.trans_lt ht, fun c hc => ?_⟩
  rcases (hn c).lt_or_gt with hh | hh
  · have e := (hmax c (mem_filter.mpr ⟨mem_insert_of_mem hc, hh⟩)).trans_lt ht
    exact ⟨iff_of_false hh.asymm e.asymm, iff_of_true hh e⟩
  · have e := ht' c (mem_filter.mpr ⟨hc, hh⟩)
    exact ⟨iff_of_true hh e, iff_of_false hh.asymm e.asymm⟩

private theorem threshold_add (a b : E) (i : ℕ) {j : ℕ} (hj : 0 < j) :
    ∃ c : E, ∀ r t : Γ, 0 < r → 0 < t → Same r t (v c) →
      (v a * r ^ (i+j) < v b * r ^ i ↔ v a * t ^ (i+j) < v b * t ^ i) ∧
      (v b * r ^ i < v a * r ^ (i+j) ↔ v b * t ^ i < v a * t ^ (i+j)) := by
  by_cases ha : v a = 0
  · refine ⟨0, fun r t hr ht _ => ?_⟩
    simp [ha, mul_pos_iff_of_pos_right (pow_pos hr i), mul_pos_iff_of_pos_right (pow_pos ht i),
      not_lt_of_ge (zero_le : (0 : Γ) ≤ _)]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (b/a) hj
  have he : v c ^ j = v b / v a := by rw [← map_pow, hc, map_div₀]
  have hp : 0 < v a := lt_of_le_of_ne zero_le (Ne.symm ha)
  have eq (x : Γ) (hx : 0 < x) :
      (v a * x ^ (i+j) < v b * x ^ i ↔ x < v c) ∧
      (v b * x ^ i < v a * x ^ (i+j) ↔ v c < x) := by
    rw [Nat.add_comm, pow_add, ← mul_assoc, mul_lt_mul_iff_left₀ (pow_pos hx i),
      mul_lt_mul_iff_left₀ (pow_pos hx i), mul_comm (v a),
      ← lt_div_iff₀ hp, ← div_lt_iff₀ hp, ← he,
      pow_lt_pow_iff_left₀ zero_le zero_le hj.ne', pow_lt_pow_iff_left₀ zero_le zero_le hj.ne']
    simp
  refine ⟨c, fun r t hr ht h => ⟨?_, ?_⟩⟩
  · exact (eq r hr).1.trans (h.1.trans (eq t ht).1.symm)
  · exact (eq r hr).2.trans (h.2.trans (eq t ht).2.symm)

theorem threshold (a b : E) (i j : ℕ) :
    ∃ c : E, ∀ r t : Γ, 0 < r → 0 < t → Same r t (v c) →
      (v a * r ^ i < v b * r ^ j ↔ v a * t ^ i < v b * t ^ j) := by
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨c, hc⟩ := threshold_add v b a i (Nat.sub_pos_of_lt h)
    rw [Nat.add_sub_of_le h.le] at hc
    exact ⟨c, fun r t hr ht he => (hc r t hr ht he).2⟩
  · subst j
    exact ⟨0, fun r t hr ht _ =>
      (mul_lt_mul_iff_left₀ (pow_pos hr i)).trans (mul_lt_mul_iff_left₀ (pow_pos ht i)).symm⟩
  · obtain ⟨c, hc⟩ := threshold_add v a b j (Nat.sub_pos_of_lt h)
    rw [Nat.add_sub_of_le h.le] at hc
    exact ⟨c, fun r t hr ht he => (hc r t hr ht he).1⟩

end CatLib.Frobenius.ValuedDescent
