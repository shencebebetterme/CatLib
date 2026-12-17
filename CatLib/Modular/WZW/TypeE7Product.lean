/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:30:28 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Cube

/-! # The alternating product at a twist collision

The alternating sum of the sixteen half-spin pairs factors as five
ordinary-root differences. Each root lies strictly between the two
affine walls for an interior label, so the product does not vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7.Collision
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def dot (a : Fin 7 → ℕ) (u : Fin 7 → ℤ) : ℤ :=
  ∑ i, u i * ((a i : ℤ)+1)

theorem dot_pos (a : Fin 7 → ℕ) (j : Fin 28) : dot a (simpleCoeff j) = position a j := by
  simp [dot,position,twicePair,Fin.sum_univ_succ,add_assoc]

def coordinate (a : Fin 7 → ℕ) (c : Fin 6) (l : Fin 5) : ℤ := dot a (roots c l)

theorem coordinate_range {k : ℕ} (a : Weight .E₇ k) (c : Fin 6) (l : Fin 5) :
    0 < coordinate a.val c l ∧ coordinate a.val c l < 2 * (E₇.shiftedLevel k : ℤ) := by
  obtain ⟨h₁,h⟩ := root_bound c l
  constructor
  · unfold coordinate dot
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (h i).1 (by positivity)
    exact ⟨1,Finset.mem_univ _,by rw [h₁]; positivity⟩
  calc
    _ ≤ ∑ i : Fin 7, (2 * E₇.comark i : ℤ) * ((a.val i : ℤ)+1) := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (by positivity)
    _ < _ := by
      have ha := a.property
      rw [level_eq] at ha
      simp [Fin.sum_univ_succ,shiftedLevel,comark,dualCoxeter]
      omega

theorem vertex_position (a : Fin 7 → ℕ) (c : Fin 6) (m : Fin 16) :
    vertex (position a (entry c 0)) (coordinate a c) (mask m) +
      correction m * (position a (left c) - position a (right c)) =
      twicePair (eps (left c)) (entry c m) * position a (entry c m) := by
  simp only [← dot_pos,dot,coordinate,vertex,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e := congrArg (· * ((a i : ℤ)+1)) (vertex_coeff c m i)
  unfold vertex at e
  linear_combination e

theorem opposite_position (a : Fin 7 → ℕ) (c : Fin 6) (m : Fin 16) :
    vertex (position a (entry c 0)) (coordinate a c) (fun i => 1 - mask m i) +
      vertex (position a (entry c 0)) (coordinate a c) (mask m) =
      -2 * (position a (left c) - position a (right c)) := by
  simp only [← dot_pos,dot,coordinate,vertex,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e := congrArg (· * ((a i : ℤ)+1)) (opposite_coeff c i)
  unfold vertex at e
  linear_combination e

theorem alternating (z : ℂ) (hz : z ≠ 0) (b : ℤ) (r : Fin 5 → ℤ) :
    (∑ m : Fin 16, (z ^ vertex b r (mask m) -
      z ^ vertex b r (fun i => 1 - mask m i))) =
    z ^ b * ∏ i, (1 - z ^ (-r i)) := by
  simp [Fin.sum_univ_succ,Fin.prod_univ_succ,mask,vertex,zpow_sub₀ hz,div_eq_mul_inv]
  ring

end CatLib.WZW.TypeE7.Collision
