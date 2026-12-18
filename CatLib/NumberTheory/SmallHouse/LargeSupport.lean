/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:00:24 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Energy
public import CatLib.NumberTheory.SmallHouse.Layer

/-! # The possible coefficient patterns at primes at least seventeen -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {m p N : ℕ} {x w : ℂ} {a : Fin p → ℂ}

theorem unit_norm {z : ℂ} (h : IsOfFinOrder z) : ‖z‖ = 1 := by
  obtain ⟨k,pos,e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact Complex.norm_eq_one_of_pow_eq_one e pos.ne'

namespace Sample
variable (A : Sample N)

theorem support_lb (ha : ∀ i, a i ∈ R N) :
    ((supportOf a).card:ℝ) ≤ ∑ i ∈ supportOf a, A.mass (a i) := by
  simpa using sum_le_sum (s := supportOf a) fun i hi =>
    A.one_le_mass (ha i) (mem_filter.mp hi).2

theorem nonunit_cost (ha : ∀ i, a i ∈ R N) {i : Fin p} (hi : i ∈ supportOf a)
    (bad : ¬ IsOfFinOrder (a i)) :
    ((supportOf a).card:ℝ) + 1/2 ≤ ∑ j ∈ supportOf a, A.mass (a j) := by
  have large : 3/2 ≤ A.mass (a i) := le_of_not_gt fun h =>
    bad (A.torsion_of_mass_lt A.pos dvd_rfl (ha i) (mem_filter.mp hi).2 h)
  have rest := sum_le_sum (s := (supportOf a).erase i) fun j hj =>
    A.one_le_mass (ha j) (mem_filter.mp (mem_of_mem_erase hj)).2
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩)] at rest
  rw [← add_sum_erase _ _ hi]
  push_cast at rest
  linarith

theorem large_support (hm : 0 < m) (hp : p.Prime) (hd : ¬p ∣ m) (dv : m*p ∣ N)
    (ha : ∀ i, a i ∈ R m) (hw : IsPrimitiveRoot w p) (e : x = eval w a)
    (mass : A.mass x < 23/6) (pl : 17 ≤ p)
    (k4 : 4 ≤ (supportOf a).card) (k7 : (supportOf a).card ≤ 7) :
    (∀ i ∈ supportOf a, IsOfFinOrder (a i)) ∧
      ((supportOf a).card = 4 ∨ ((supportOf a).card = 5 ∧
        ∀ i ∈ supportOf a, ∀ j ∈ supportOf a, a i = a j)) := by
  let s := supportOf a
  let t := ∑ i ∈ s, A.mass (a i)
  have mem (i) := ring_mono ((dvd_mul_right m p).trans dv) (ha i)
  have lb : (s.card:ℝ) ≤ t := A.support_lb mem
  have nn : 0 ≤ A.energy a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => A.mass_nonneg _
  have pp : (17:ℝ) ≤ p := by exact_mod_cast pl
  have lo : (4:ℝ) ≤ s.card := by exact_mod_cast k4
  have hi : (s.card:ℝ) ≤ 7 := by exact_mod_cast k7
  have lt : 2 * ((p:ℝ)-s.card)*t + A.energy a < 2*(p-1:ℝ)*(23/6) :=
    (A.distance_formula hm hp hd dv ha hw e).symm.trans_lt
      (mul_lt_mul_of_pos_left mass (by linarith))
  have base := mul_le_mul_of_nonneg_left lb (by linarith : (0:ℝ) ≤ p - s.card)
  have k5 : s.card ≤ 5 := by
    by_contra! h
    have b : (6:ℝ) ≤ s.card := by exact_mod_cast h
    nlinarith only [base,lt,nn,pp,mul_nonneg (sub_nonneg.mpr b)
      (by linarith : (0:ℝ) ≤ p-6-s.card)]
  have same (i j) (hi : i ∈ s) (hj : j ∈ s) (ne : a i ≠ a j) :
      s.card = 4 ∧ t < 9/2 := by
    have g : 2 * ((s.card:ℝ)-1) ≤ A.energy a := A.energy_gap mem hi hj ne
    have eq : s.card = 4 := by
      by_contra h
      have k : s.card = 5 := by change 4 ≤ s.card at k4; omega
      rw [k] at lt g base
      norm_num at lt g base
      linarith
    rw [eq] at lt g
    norm_num at lt g
    refine ⟨eq,?_⟩
    by_contra! big
    nlinarith [mul_nonneg (show (0:ℝ) ≤ p-4 by linarith) (sub_nonneg.mpr big)]
  constructor
  · intro i hi'
    by_contra bad
    by_cases diff : ∃ j ∈ s, a i ≠ a j
    · obtain ⟨j,hj,ne⟩ := diff
      have l : (s.card:ℝ)+1/2 ≤ t := A.nonunit_cost mem hi' bad
      linarith [(same i j hi' hj ne).2]
    push Not at diff
    have high : 3/2 ≤ A.mass (a i) := le_of_not_gt fun h =>
      bad (A.torsion_of_mass_lt A.pos dvd_rfl (mem i) (mem_filter.mp hi').2 h)
    have six : 6 ≤ t := by
      unfold t
      rw [sum_congr (s₁ := s) rfl (show ∀ j ∈ s, A.mass (a j) = A.mass (a i) from
        fun j hj => by rw [diff j hj]),sum_const,nsmul_eq_mul]
      nlinarith
    have five : (s.card:ℝ) ≤ 5 := by exact_mod_cast k5
    nlinarith only [lt,nn,pp,five,mul_nonneg (show (0:ℝ) ≤ p-s.card by linarith)
      (sub_nonneg.mpr six)]
  · change 4 ≤ s.card at k4
    by_cases eq : s.card = 4
    · exact .inl eq
    exact .inr ⟨show s.card = 5 by omega,fun i hi j hj =>
      Classical.byContradiction fun ne => eq (same i j hi hj ne).1⟩

end Sample

end CatLib.CyclotomicMean
