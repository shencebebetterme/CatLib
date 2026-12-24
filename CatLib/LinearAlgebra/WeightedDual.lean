/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:22:28 +08:00
-/
module

public import CatLib.LinearAlgebra.WeightedLp

/-! # Finite weighted norm bounds

Supremum tests in terms of densities, and a two-space Hölder
inequality with an arbitrary subcoupling of the measures.
-/

@[expose] public section
noncomputable section
namespace CatLib.WeightedLp
open Finset
set_option maxHeartbeats 650000
variable {I J E G : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E] [NormedAddCommGroup G]
    {w : I → ℝ} {v : J → ℝ} (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j)
include hw

theorem lp_le_of_density {a R : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hR : 0 ≤ R) {f : I → E} {d : I → ℝ} (hd : Density w d)
    (h : ∀ i, ‖f i‖ ≤ R * d i ^ a) : lp w a f ≤ R := by
  apply norm_le_of_density hw ha.1 ha.2 hR
  intro e he
  refine le_trans ?_ (mul_le_of_le_one_right hR (density_bound hw hd he ha.1 ha.2))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc R]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (he.1 i) _)
  rw [mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (h i) (hw i).le

theorem lp_le_one {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {f : I → E} {d : I → ℝ} (hd : Density w d)
    (h : ∀ i, ‖f i‖ ≤ d i ^ a) : lp w a f ≤ 1 :=
  lp_le_of_density hw ha zero_le_one hd (fun i => by rw [one_mul]; exact h i)

omit hw in
theorem lp_congr {w : I → ℝ} {a : ℝ} {f : I → E} {g : I → G} (h : ∀ i, ‖f i‖ = ‖g i‖) :
    lp w a f = lp w a g := by
  unfold lp
  have e : ‖f‖ = ‖g‖ := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact fun i => (h i).trans_le (norm_le_pi_norm _ _)
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i => (h i).symm.trans_le (norm_le_pi_norm _ _)
  simp_rw [e,h]

omit hw in
theorem pair_density_bound {M : I → J → ℝ} (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ w i) (hc : ∀ j, ∑ i, M i j ≤ v j)
    {d : I → ℝ} {e : J → ℝ} (hd : Density w d) (he : Density v e)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, ∑ j, M i j * (d i ^ a * e j ^ (1-a)) ≤ 1 := by
  have b := sub_nonneg.mpr ha.2
  have r : ∑ i, ∑ j, M i j * d i ≤ 1 := by
    simp_rw [← sum_mul]
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (hd.1 i)).trans hd.2
  have c : ∑ i, ∑ j, M i j * e j ≤ 1 := by
    rw [sum_comm]
    simp_rw [← sum_mul]
    exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (he.1 j)).trans he.2
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left r ha.1)
    (mul_le_mul_of_nonneg_left c b)).trans_eq (by ring))
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply (mul_le_mul_of_nonneg_left (Real.geom_mean_le_arith_mean2_weighted
    ha.1 b (hd.1 i) (he.1 j) (add_sub_cancel _ _)) (hn i j)).trans_eq
  ring

include hv in
theorem kernel_holder {M : I → J → ℝ} (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ w i) (hc : ∀ j, ∑ i, M i j ≤ v j)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (f : I → E) (g : J → G) :
    ∑ i, ∑ j, M i j * (‖f i‖ * ‖g j‖) ≤ lp w a f * lp v (1-a) g := by
  obtain ⟨d,hd,u⟩ := density hw ha.1 f
  obtain ⟨e,he,z⟩ := density hv (sub_nonneg.mpr ha.2) g
  have p := lp_nonneg hw a f
  refine le_trans ?_ (mul_le_of_le_one_right (mul_nonneg p (lp_nonneg hv _ _))
    (pair_density_bound hn hr hc hd he ha))
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (u i) (z j) (norm_nonneg _)
    (mul_nonneg p (Real.rpow_nonneg (hd.1 i) _))) (hn i j)).trans_eq
  ring

end CatLib.WeightedLp
