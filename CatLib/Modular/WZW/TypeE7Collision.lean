/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:32:31 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Product

/-! # Separating E₇ shifts with equal twist

The sixteen nontrivial terms in the difference of the two vector
probes give the alternating product in `TypeE7Product`. The other
terms cancel pairwise or individually.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {k l : ℕ}

theorem position_shift (a : Weight .E₇ k) (x : Weight .E₇ l) (i : Fin 28)
    (h : x.degree = a.degree + eps i) (j : Fin 28) :
    position x.val j = position a.val j + twicePair (eps i) j := by
  have e (m : Fin 7) : (x.val m : ℤ) = (a.val m : ℤ) + eps i m := congrFun h m
  simp only [position,twicePair,e]
  ring

namespace Collision
variable (c : Fin 6)

theorem product_ne (a : Weight .E₇ k) :
    (v k - (v k)⁻¹) *
    ((v k) ^ position a.val (entry c 0) *
      ∏ i, (1 - (v k) ^ (-coordinate a.val c i))) ≠ 0 := by
  have hv := v_ne_zero k
  refine mul_ne_zero (sub_ne_zero.mpr ?_) (mul_ne_zero (zpow_ne_zero _ hv) ?_)
  · intro h
    have e := (v_primitive k).pow_ne_one_of_pos_of_lt (l := 2) (by decide)
      (by rw [shiftedLevel, show E₇.dualCoxeter = 18 from by decide]; omega)
    apply e
    rw [sq]
    nth_rw 2 [h]
    exact mul_inv_cancel₀ hv
  rw [Finset.prod_ne_zero_iff]
  intro i _
  apply sub_ne_zero.mpr
  rw [zpow_neg,ne_comm,Ne,inv_eq_one]
  have h := coordinate_range a c i
  have hn := (v_primitive k).pow_ne_one_of_pos_of_lt
    (l := (coordinate a.val c i).toNat) (by omega) (by omega)
  rwa [← zpow_natCast, Int.toNat_of_nonneg h.1.le] at hn

theorem alternating_ne (a : Weight .E₇ k)
    (e : letter k a.val (left c) = letter k a.val (right c)) :
    (v k - (v k)⁻¹) *
      (∑ m, ((v k) ^ (twicePair (eps (left c)) (entry c m) * position a.val (entry c m)) -
        ((v k) ^ (twicePair (eps (left c)) (entry c m) * position a.val (entry c m)))⁻¹)) ≠ 0 := by
  have hv := v_ne_zero k
  rw [letter_eq,letter_eq] at e
  have e₁ : ∀ n : ℤ, (v k) ^ (n * (position a.val (left c) - position a.val (right c))) = 1 := by
    intro n
    rw [mul_comm,zpow_mul,zpow_sub₀ hv,e,div_self (zpow_ne_zero _ hv),one_zpow]
  have hp := product_ne c a
  rw [← alternating _ hv] at hp
  convert hp using 2
  apply Finset.sum_congr rfl
  intro m _
  rw [← vertex_position, zpow_add₀ hv, e₁, mul_one]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  rw [← zpow_add₀ hv,add_comm,opposite_position,e₁]

def change (a : Weight .E₇ k) (j : Fin 28) : ℂ :=
  let p := position a.val j + twicePair (eps (left c)) j
  let q := position a.val j + twicePair (eps (right c)) j
  (v k ^ p + (v k ^ p)⁻¹) - (v k ^ q + (v k ^ q)⁻¹)

theorem change_entry (a : Weight .E₇ k) (m : Fin 16) :
    change c a (entry c m) = (v k - (v k)⁻¹) *
      ((v k) ^ (twicePair (eps (left c)) (entry c m) * position a.val (entry c m)) -
        ((v k) ^ (twicePair (eps (left c)) (entry c m) * position a.val (entry c m)))⁻¹) := by
  rcases entry_pair c m with ⟨e,f⟩ | ⟨e,f⟩ <;>
    simp [change,e,f,zpow_add₀ (v_ne_zero k), zpow_neg] <;> ring

theorem change_other (a : Weight .E₇ k)
    (e : letter k a.val (left c) = letter k a.val (right c)) :
    ∑ m : Fin 12, change c a (index c (m.natAdd 16)) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := index_last c
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  have h : ∑ m : Fin 10, change c a (index c (m.natAdd 18)) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    simp only [change,h₄,sub_self]
  change change c a (index c 16) + (change c a (index c 17) + ∑ m : Fin 10,
    change c a (index c (m.natAdd 18))) = 0
  rw [h,h₁,h₂,add_zero]
  rw [letter_eq,letter_eq] at e
  simp only [change,h₃,eps_length,zpow_add₀ (v_ne_zero k),e]
  ring

theorem separation (a : Weight .E₇ k) (x y' : Weight .E₇ l)
    (hx : x.degree = a.degree + eps (left c))
    (hy : y'.degree = a.degree + eps (right c))
    (e : letter k a.val (left c) = letter k a.val (right c)) :
    (∑ j, y k x.val j) ≠ ∑ j, y k y'.val j := by
  rw [← sub_ne_zero, ← Finset.sum_sub_distrib]
  simp only [y,letter_eq,position_shift a x _ hx, position_shift a y' _ hy]
  change ∑ j, change c a j ≠ 0
  let σ := Equiv.ofBijective _ (index_bijective c)
  rw [← Equiv.sum_comp σ]
  change ∑ j, change c a (index c j) ≠ 0
  rw [Fin.sum_univ_add (a := 16) (b := 12),change_other c a e,add_zero]
  have h := alternating_ne c a e
  rw [Finset.mul_sum] at h
  simp_rw [← change_entry] at h
  exact h

end Collision

open Collision in
theorem vector_collision (a : Weight .E₇ k) (x x' : Weight .E₇ l) (i j : Fin 28)
    (hx : x.degree = a.degree + eps i) (hx' : x'.degree = a.degree + eps j)
    (e : letter k a.val i = letter k a.val j)
    (h : (i = 0 ∧ (j = 11 ∨ j = 19 ∨ j = 22 ∨ j = 25)) ∨
      (i = 5 ∧ j = 6) ∨ (i = 12 ∧ j = 6)) :
    (∑ m, y k x.val m) ≠ ∑ m, y k x'.val m := by
  rcases h with ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact separation 0 a x x' hx hx' e
  · exact separation 1 a x x' hx hx' e
  · exact separation 2 a x x' hx hx' e
  · exact separation 3 a x x' hx hx' e
  · exact separation 4 a x x' hx hx' e
  · exact separation 5 a x x' hx hx' e

end CatLib.WZW.TypeE7
