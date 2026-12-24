/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:04:34 +08:00
-/
module

public import CatLib.FusionRing.Analysis.ConvolutionKernel
public import CatLib.LinearAlgebra.YoungKernel

/-! # Young's inequality for arbitrary fusion weights

Liu–Palcoux–Wu, Propositions 5.1, 5.6, 5.9, 5.10 and Theorem 5.11.
For arbitrary masses, the best simultaneous bound is determined by
products of atoms. Multiplicative weights give constant one and
multiplicativity of the one-norm on the positive cone.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
open Finset WeightedLp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

def lpNorm (a : ℝ) (x : I → ℂ) := lp P.measure a x

theorem lpNorm_infty (x : I → ℂ) : P.lpNorm 0 x = ‖x‖ := lp_zero _ _

theorem lpNorm_one (x : I → ℂ) : P.lpNorm 1 x = ∑ i, P.measure i * ‖x i‖ := lp_one _ _

theorem lpNorm_point (i : I) : P.lpNorm 1 (point i) = P.measure i := by
  rw [P.lpNorm_one,sum_eq_single i]
  · rw [point_self,norm_one,mul_one]
  · exact fun j _ h => by rw [point_apply,ite_eq_right h,norm_zero,mul_zero]
  · exact fun h => (h (mem_univ i)).elim

theorem lpNorm_point_convolution (i j : I) :
    P.lpNorm 1 (P.convolution (point i) (point j)) = ∑ k, P.kernel i j k := by
  rw [P.lpNorm_one]
  exact sum_congr rfl fun k _ => by
    simpa only [norm_mul,
      Complex.norm_of_nonneg (P.measure_pos k).le,Complex.norm_of_nonneg (P.kernel_nonneg i j k)]
      using congrArg norm (P.point_convolution i j k)

def Young (C : ℝ) : Prop :=
  ∀ (a b r : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    a + b = 1 + r → ∀ f g, P.lpNorm r (P.convolution f g) ≤ C * (P.lpNorm a f * P.lpNorm b g)

theorem kernel_marginals {C : ℝ}
    (h : ∀ i j, ∑ k, P.kernel i j k ≤ C * (P.measure i * P.measure j)) :
    Marginals P.measure P.measure P.measure C P.kernel := by
  refine ⟨P.kernel_nonneg,?_,?_,fun i j => by rw [mul_assoc]; exact h i j⟩
  · intro j k
    simp_rw [fun i => P.kernel_right i j k]
    simpa only [P.measure_dual,mul_assoc,mul_comm (P.measure k)] using h k (P.dual j)
  · intro i k
    simp_rw [fun j => P.kernel_left i j k]
    simpa only [P.measure_dual,mul_assoc] using h (P.dual i) k

theorem young_iff (C : ℝ) :
    P.Young C ↔ ∀ i j, ∑ k, P.kernel i j k ≤ C * (P.measure i * P.measure j) := by
  constructor
  · intro h i j
    simpa only [P.lpNorm_point,P.lpNorm_point_convolution] using
      h 1 1 1 (by simp) (by simp) (by simp) rfl (point i) (point j)
  intro h
  have m := P.kernel_marginals h
  have hC : 0 ≤ C := by
    simpa only [P.measure_unit,mul_one] using le_trans
      (sum_nonneg fun k _ => P.kernel_nonneg _ _ k) (h P.unit P.unit)
  intro a b r ha hb hr eq f g
  exact m.young P.measure_pos P.measure_pos P.measure_pos hC ha hb hr eq (P.convolution_bound f g)

theorem young_iff_coeff (C : ℝ) :
    P.Young C ↔ ∀ i j, ∑ k, P.fusionBasis.coeff i j k * P.weight k ≤
      C * (P.weight i * P.weight j) := by
  rw [P.young_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [P.kernel_sum,show C * (P.measure i * P.measure j) =
    P.weight i * P.weight j * (C * (P.weight i * P.weight j)) by unfold measure; ring]
  exact mul_le_mul_iff_right₀ (mul_pos (P.weight_pos i) (P.weight_pos j))

theorem young_of_multiplicative (h : P.weights.Multiplicative) : P.Young 1 :=
  (P.young_iff _).mpr fun i j => by rw [P.kernel_multiplicative h,one_mul]

theorem young (h : P.weights.Multiplicative) {a b r : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (eq : a+b = 1+r) (f g : I → ℂ) :
    P.lpNorm r (P.convolution f g) ≤ P.lpNorm a f * P.lpNorm b g := by
  simpa only [one_mul] using P.young_of_multiplicative h a b r ha hb hr eq f g

theorem young_one (h : P.weights.Multiplicative) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (f g : I → ℂ) :
    P.lpNorm a (P.convolution f g) ≤ P.lpNorm a f * P.lpNorm 1 g :=
  P.young h ha (by simp) ha (add_comm _ _) _ _

theorem young_infty (h : P.weights.Multiplicative) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (f g : I → ℂ) :
    ‖P.convolution f g‖ ≤ P.lpNorm a f * P.lpNorm (1-a) g := by
  rw [← P.lpNorm_infty]
  exact P.young h ha ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩ (by simp) (by ring) _ _

theorem convolution_l1 {x y : I → ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P.lpNorm 1 (P.convolution x y) =
      ∑ i, ∑ j, (∑ k, P.kernel i j k) * (‖x i‖ * ‖y j‖) := by
  rw [P.lpNorm_one]
  simp_rw [P.convolution_bound_eq hx hy]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [sum_mul]

theorem convolution_l1_eq (h : P.weights.Multiplicative)
    {x y : I → ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P.lpNorm 1 (P.convolution x y) = P.lpNorm 1 x * P.lpNorm 1 y := by
  rw [P.convolution_l1 hx hy,P.lpNorm_one,P.lpNorm_one,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [P.kernel_multiplicative h]
  ring

theorem multiplicative_iff_l1 :
    P.weights.Multiplicative ↔ ∀ x y : I → ℂ, 0 ≤ x → 0 ≤ y →
      P.lpNorm 1 (P.convolution x y) = P.lpNorm 1 x * P.lpNorm 1 y := by
  refine ⟨fun h _ _ => P.convolution_l1_eq h,fun h i j => ?_⟩
  have m := h _ _ (point_nonneg i) (point_nonneg j)
  rw [P.lpNorm_point_convolution,P.lpNorm_point,P.lpNorm_point,P.kernel_sum,
    measure,measure,← mul_pow,sq] at m
  exact (mul_left_cancel₀ (mul_pos (P.weight_pos i) (P.weight_pos j)).ne' m).symm

end CatLib.FusionBialgebra
