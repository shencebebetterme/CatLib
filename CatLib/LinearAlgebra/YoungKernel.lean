/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:02:27 +08:00
-/
module

public import CatLib.LinearAlgebra.WeightedLp

/-! # Young's inequality for a positive kernel on three finite sets

Bound the three pair marginals by the corresponding product measures.
Weighted AM–GM then gives Young's inequality for all exponents,
including the endpoints. Neither commutativity nor associativity is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.WeightedLp
open Finset
set_option maxHeartbeats 650000
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {u : I → ℝ} {v : J → ℝ} {w : K → ℝ} {C : ℝ}
    {T : I → J → K → ℝ}

structure Marginals (u : I → ℝ) (v : J → ℝ) (w : K → ℝ) (C : ℝ)
    (T : I → J → K → ℝ) : Prop where
  nonneg : ∀ i j k, 0 ≤ T i j k
  sum_left : ∀ j k, ∑ i, T i j k ≤ C * v j * w k
  sum_middle : ∀ i k, ∑ j, T i j k ≤ C * u i * w k
  sum_right : ∀ i j, ∑ k, T i j k ≤ C * u i * v j

theorem three_density {x y z a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (eq : a+b+c = 2) :
    x ^ a * y ^ b * z ^ c ≤ (1-a) * (y*z) + (1-b) * (x*z) + (1-c) * (x*y) := by
  have p := sub_nonneg.mpr ha
  have q := sub_nonneg.mpr hb
  have r := sub_nonneg.mpr hc
  apply le_trans _ (Real.geom_mean_le_arith_mean3_weighted p q r (mul_nonneg hy hz)
    (mul_nonneg hx hz) (mul_nonneg hx hy) (by linarith))
  conv_lhs =>
    rw [show a = 1-b + (1-c) by linarith,Real.rpow_add_of_nonneg hx q r]
  conv_lhs =>
    arg 1
    arg 2
    rw [show b = 1-a + (1-c) by linarith,Real.rpow_add_of_nonneg hy p r]
  conv_lhs =>
    arg 2
    rw [show c = 1-a + (1-b) by linarith,Real.rpow_add_of_nonneg hz p q]
  rw [Real.mul_rpow hy hz,Real.mul_rpow hx hz,Real.mul_rpow hx hy]
  exact le_of_eq (by ring)

theorem marginal_bound {x : I → ℝ} {y : J → ℝ} (hu : ∀ i, 0 < u i)
    (_hv : ∀ j, 0 < v j) (hC : 0 ≤ C) (hx : Density u x) (hy : Density v y)
    (t : I → J → ℝ) (m : ∀ i j, t i j ≤ C * u i * v j) :
    ∑ j, ∑ i, t i j * (x i * y j) ≤ C := by
  calc
    _ ≤ C * (∑ i, u i * x i) * (∑ j, v j * y j) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_sum,sum_mul]
      refine sum_le_sum fun i _ => ?_
      apply (mul_le_mul_of_nonneg_right (m i j) (mul_nonneg (hx.1 _) (hy.1 _))).trans_eq
      ring
    _ ≤ _ := by
      apply (mul_le_of_le_one_right (mul_nonneg hC
        (sum_nonneg fun i _ => mul_nonneg (hu i).le (hx.1 i))) hy.2).trans
      exact mul_le_of_le_one_right hC hx.2

variable (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hw : ∀ k, 0 < w k) (hC : 0 ≤ C)
include hu hv hw hC

theorem Marginals.densities (m : Marginals u v w C T) {a b c : ℝ}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (eq : a+b+c = 2)
    {x : I → ℝ} {y : J → ℝ} {z : K → ℝ} (hx : Density u x) (hy : Density v y)
    (hz : Density w z) :
    ∑ k, ∑ i, ∑ j, T i j k * (x i ^ a * y j ^ b * z k ^ c) ≤ C := by
  have l : ∑ k, ∑ i, ∑ j, T i j k * (y j * z k) ≤ C := by
    refine le_trans (le_of_eq ?_) (marginal_bound hv hw hC hy hz _ m.sum_left)
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    simp only [sum_mul]
  have p : ∑ k, ∑ i, ∑ j, T i j k * (x i * z k) ≤ C := by
    simpa only [sum_mul] using marginal_bound hu hw hC hx hz _ m.sum_middle
  have r : ∑ k, ∑ i, ∑ j, T i j k * (x i * y j) ≤ C := by
    refine le_trans (le_of_eq ?_) (marginal_bound hu hv hC hx hy _ m.sum_right)
    rw [sum_comm,sum_comm (f := fun j i => (∑ k, T i j k) * (x i * y j))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [sum_mul]
  refine le_trans ?_ ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ha))
    (mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hb)))
    (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hc))).trans_eq (by linear_combination -C * eq))
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply (mul_le_mul_of_nonneg_left
    (three_density (hx.1 i) (hy.1 j) (hz.1 k) ha hb hc eq) (m.nonneg _ _ _)).trans_eq
  ring

theorem Marginals.young {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] (m : Marginals u v w C T)
    {a b r : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (eq : a + b = 1 + r)
    {f : I → E} {g : J → F} {h : K → G}
    (bound : ∀ k, w k * ‖h k‖ ≤ ∑ i, ∑ j, T i j k * (‖f i‖ * ‖g j‖)) :
    lp w r h ≤ C * (lp u a f * lp v b g) := by
  obtain ⟨x,hx,fx⟩ := density hu ha.1 f
  obtain ⟨y,hy,gy⟩ := density hv hb.1 g
  have p := lp_nonneg hu a f
  have q := lp_nonneg hv b g
  apply norm_le_of_density hw hr.1 hr.2 (mul_nonneg hC (mul_nonneg p q))
  intro z hz
  have H := m.densities hu hv hw hC ha.2 hb.2 (sub_le_self 1 hr.1)
    (by linarith) hx hy hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right H (mul_nonneg p q))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  apply (mul_le_mul_of_nonneg_right (bound k) (Real.rpow_nonneg (hz.1 k) _)).trans
  simp only [sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (fx i) (gy j) (norm_nonneg _) (mul_nonneg p (Real.rpow_nonneg (hx.1 _) _)))
    (m.nonneg _ _ _)) (Real.rpow_nonneg (hz.1 k) _)).trans_eq
  ring

end CatLib.WeightedLp
