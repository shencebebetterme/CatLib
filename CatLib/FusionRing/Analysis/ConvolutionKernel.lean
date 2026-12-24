/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:03:33 +08:00
-/
module

public import CatLib.FusionRing.Analysis.DualJones

/-! # The three-variable kernel of fusion convolution

The kernel is the structure tensor times the three square roots of
atom masses. Its symmetries give the three marginals from a single
product calculation, also for noncommutative fusion algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

def measure (i : I) := P.weight i ^ 2

theorem measure_pos (i : I) : 0 < P.measure i := pow_pos (P.weight_pos i) 2

theorem measure_ne (i : I) : (P.measure i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.measure_pos i).ne'

theorem measure_unit : P.measure P.unit = 1 := by rw [measure,P.weight_unit,one_pow]

theorem measure_dual (i : I) : P.measure (P.dual i) = P.measure i := by
  rw [measure,P.weight_dual,measure]

theorem measure_integral (i : I) : (P.measure i : ℂ) = P.integral (point i) := by
  simp [measure,P.integral_sum,point_apply,mul_ite]

def kernel (i j k : I) :=
  P.weight i * P.weight j * P.weight k * P.fusionBasis.coeff i j k

theorem kernel_nonneg (i j k : I) : 0 ≤ P.kernel i j k :=
  mul_nonneg (mul_pos (mul_pos (P.weight_pos i) (P.weight_pos j)) (P.weight_pos k)).le
    (P.fusionBasis.coeff_nonneg _ _ _)

theorem kernel_pos_iff (i j k : I) :
    0 < P.kernel i j k ↔ 0 < P.fusionBasis.coeff i j k :=
  mul_pos_iff_of_pos_left (mul_pos (mul_pos (P.weight_pos i) (P.weight_pos j)) (P.weight_pos k))

theorem kernel_left (i j k : I) : P.kernel i j k = P.kernel (P.dual i) k j := by
  rw [kernel,kernel,P.weight_dual,P.fusionBasis.coeff_frobenius i j k]
  change _ * P.fusionBasis.coeff (P.dual i) k j = _
  ring

theorem kernel_right (i j k : I) : P.kernel i j k = P.kernel k (P.dual j) i := by
  rw [kernel,kernel,P.weight_dual,P.fusionBasis.coeff_frobenius_right i j k]
  change _ * P.fusionBasis.coeff k (P.dual j) i = _
  ring

theorem kernel_sum (i j : I) : ∑ k, P.kernel i j k =
    P.weight i * P.weight j * ∑ k, P.fusionBasis.coeff i j k * P.weight k := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by unfold kernel; ring

theorem kernel_multiplicative (h : P.weights.Multiplicative) (i j : I) :
    ∑ k, P.kernel i j k = P.measure i * P.measure j := by
  rw [P.kernel_sum]
  change _ * (∑ k, P.fusionBasis.coeff i j k * P.weights.value k) = _
  rw [← h]
  change _ * (P.weight i * P.weight j) = _
  unfold measure
  ring

theorem point_convolution (i j k : I) :
    (P.measure k : ℂ) * P.convolution (point i) (point j) k = (P.kernel i j k : ℂ) := by
  have e := P.fusionBasis.coeff_eq i j k
  change P.atomBasis.repr (P.atomBasis i * P.atomBasis j) k = _ at e
  rw [P.atomBasis_coord,P.atomBasis_apply,P.atomBasis_apply] at e
  rw [convolution,P.fourier_point,P.fourier_point,smul_mul_assoc,mul_smul_comm,
    map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    kernel,measure,Complex.ofReal_pow,Complex.ofReal_mul,← e,Complex.ofReal_mul,
    Complex.ofReal_mul]
  ring

theorem convolution_kernel (x y : I → ℂ) (k : I) :
    (P.measure k : ℂ) * P.convolution x y k =
      ∑ i, ∑ j, (P.kernel i j k : ℂ) * (x i * y j) := by
  conv_lhs => rw [expand_points x,expand_points y]
  simp only [convolution,map_sum,map_smul,sum_mul,mul_sum,smul_mul_assoc,
    mul_smul_comm,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← P.point_convolution,convolution]
  ring

theorem convolution_bound (x y : I → ℂ) (k : I) :
    P.measure k * ‖P.convolution x y k‖ ≤ ∑ i, ∑ j, P.kernel i j k * (‖x i‖ * ‖y j‖) := by
  rw [← Complex.norm_of_nonneg (P.measure_pos k).le,← norm_mul,P.convolution_kernel]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
  exact le_of_eq (sum_congr rfl fun j _ => by
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg (P.kernel_nonneg _ _ _)])

theorem norm_eq_re {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  have e := Complex.nonneg_iff.mp h
  rw [← Complex.norm_of_nonneg e.1,show (z.re : ℂ) = z from Complex.ext rfl e.2]

theorem convolution_nonneg {x y : I → ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ P.convolution x y :=
  P.schur _ _ hx hy

theorem convolution_bound_eq {x y : I → ℂ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : I) :
    P.measure k * ‖P.convolution x y k‖ = ∑ i, ∑ j, P.kernel i j k * (‖x i‖ * ‖y j‖) := by
  rw [norm_eq_re (P.convolution_nonneg hx hy k)]
  have e := congrArg Complex.re (P.convolution_kernel x y k)
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.re_sum,Complex.mul_re,
    fun i => (Complex.nonneg_iff.mp (hx i)).2.symm,zero_mul,sub_zero] at e
  simpa only [fun i => norm_eq_re (hx i),fun i => norm_eq_re (hy i)] using e

end CatLib.FusionBialgebra
