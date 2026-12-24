/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:06:47 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Support

/-! # The sum-set estimate and its equality case

Liu–Palcoux–Wu, Theorems 5.19 and 6.17 (1)–(2).
Use nonempty supports and the standard multiplicative weights.
The pointwise upper bound is saturated precisely on the support.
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

theorem lpNorm_one_mono {x y : I → ℂ} (hx : 0 ≤ x) (h : x ≤ y) :
    P.lpNorm 1 x ≤ P.lpNorm 1 y := by
  rw [P.lpNorm_one,P.lpNorm_one]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.measure_pos i).le
  rw [norm_eq_re (hx i),norm_eq_re ((hx.trans h) i)]
  exact (Complex.le_def.mp (h i)).1

theorem eq_of_lpNorm_one {x y : I → ℂ} (hx : 0 ≤ x) (h : x ≤ y)
    (e : P.lpNorm 1 x = P.lpNorm 1 y) : x = y := by
  rw [P.lpNorm_one,P.lpNorm_one] at e
  have a (i : I) (_ : i ∈ univ) : P.measure i * ‖x i‖ ≤ P.measure i * ‖y i‖ := by
    rw [norm_eq_re (hx i),norm_eq_re ((hx.trans h) i)]
    exact mul_le_mul_of_nonneg_left (Complex.le_def.mp (h i)).1 (P.measure_pos i).le
  ext1 i
  have s := mul_left_cancel₀ (P.measure_pos i).ne' ((sum_eq_sum_iff_of_le a).mp e i (mem_univ _))
  rw [norm_eq_re (hx i),norm_eq_re ((hx.trans h) i)] at s
  exact Complex.ext s (Complex.le_def.mp (h i)).2

theorem lpNorm_one_smul {r : ℝ} (hr : 0 ≤ r) (x : I → ℂ) :
    P.lpNorm 1 ((r : ℂ) • x) = P.lpNorm 1 x * r := by
  rw [P.lpNorm_one,P.lpNorm_one,sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [Pi.smul_apply,norm_smul,Complex.norm_of_nonneg hr,mul_comm r,mul_assoc]

theorem lpNorm_one_nonneg (x : I → ℂ) : 0 ≤ P.lpNorm 1 x :=
  WeightedLp.lp_nonneg P.measure_pos _ _

omit [Fintype I] in
theorem supportProj_smul {r : ℂ} (hr : r ≠ 0) (x : I → ℂ) :
    supportProj (r • x) = supportProj x := by
  ext1 i
  simp [supportProj,indicator,hr]

theorem le_smul_support {r : ℝ} {x : I → ℂ} (hx : 0 ≤ x) (h : ‖x‖ ≤ r) :
    x ≤ (r : ℂ) • supportProj x := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases e : x i = 0
  · simp [supportProj,indicator,e]
  rw [show supportProj x i = 1 from indicator_eq_one.mpr e,mul_one]
  rw [Complex.le_def,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨by rw [← norm_eq_re (hx i)]; exact (norm_le_pi_norm x i).trans h,
    (Complex.nonneg_iff.mp (hx i)).2.symm⟩

theorem lpNorm_one_le_size {r : ℝ} {x : I → ℂ} (hx : 0 ≤ x) (h : ‖x‖ ≤ r) :
    P.lpNorm 1 x ≤ P.size x * r := by
  rw [size,← P.lpNorm_one_smul ((norm_nonneg x).trans h)]
  exact P.lpNorm_one_mono hx (le_smul_support hx h)

variable {P} (m : P.weights.Multiplicative) {p q : I → ℂ}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
include m hp hq

theorem convolution_projection_norm : ‖P.convolution p q‖ ≤ P.size q := by
  rw [P.size_projection hq]
  have b := P.young_infty m (a := 0) (by simp) p q
  rw [P.lpNorm_infty,sub_zero] at b
  exact b.trans (mul_le_of_le_one_left (P.lpNorm_one_nonneg _) (projection_le_one hp))

theorem sum_set_left (nq : q ≠ 0) : P.size p ≤ P.size (P.convolution p q) := by
  have h := P.lpNorm_one_le_size
    (P.convolution_nonneg (projection_nonneg hp) (projection_nonneg hq))
    (convolution_projection_norm m hp hq)
  rw [P.convolution_l1_eq m (projection_nonneg hp) (projection_nonneg hq),
    ← P.size_projection hp,← P.size_projection hq] at h
  exact le_of_mul_le_mul_right h (P.size_pos nq)

theorem sum_set_right (np : p ≠ 0) : P.size q ≤ P.size (P.convolution p q) := by
  have b := P.young_infty m (a := 1) (by simp) p q
  rw [sub_self,P.lpNorm_infty,← P.size_projection hp] at b
  have n := b.trans (mul_le_of_le_one_right
    (show 0 ≤ P.size p from (P.size_pos np).le) (projection_le_one hq))
  have h := P.lpNorm_one_le_size
    (P.convolution_nonneg (projection_nonneg hp) (projection_nonneg hq)) n
  rw [P.convolution_l1_eq m (projection_nonneg hp) (projection_nonneg hq),
    ← P.size_projection hp,← P.size_projection hq,mul_comm (P.size p)] at h
  exact le_of_mul_le_mul_right h (P.size_pos np)

omit hp hq in
theorem sum_set {x y : I → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    max (P.size x) (P.size y) ≤ P.size (P.convolution (supportProj x) (supportProj y)) := by
  have a : IsStarProjection (supportProj x) := indicator_projection _
  have b : IsStarProjection (supportProj y) := indicator_projection _
  have l := sum_set_left m a b (supportProj_nonzero hy)
  have r := sum_set_right m a b (supportProj_nonzero hx)
  rw [P.size_projection a] at l
  rw [P.size_projection b] at r
  exact max_le l r

theorem sum_set_eq (h : P.size (P.convolution p q) = P.size p) :
    P.convolution p q = (P.size q : ℂ) • supportProj (P.convolution p q) := by
  have a := P.convolution_nonneg (projection_nonneg hp) (projection_nonneg hq)
  apply P.eq_of_lpNorm_one a (le_smul_support a (convolution_projection_norm m hp hq))
  rw [P.lpNorm_one_smul (show 0 ≤ P.size q from P.lpNorm_one_nonneg _),
    P.convolution_l1_eq m (projection_nonneg hp) (projection_nonneg hq),
    ← P.size_projection hp,← P.size_projection hq,← h]
  rfl

theorem sum_set_eq_iff (nq : q ≠ 0) :
    P.size (P.convolution p q) = P.size p ↔
      IsStarProjection ((P.size q : ℂ)⁻¹ • P.convolution p q) := by
  have n := Complex.ofReal_ne_zero.mpr (P.size_pos nq).ne'
  constructor
  · intro h
    rw [sum_set_eq m hp hq h,inv_smul_smul₀ n]
    exact indicator_projection _
  intro h
  have e := P.size_projection h
  rw [size,supportProj_smul (inv_ne_zero n),← Complex.ofReal_inv,
    P.lpNorm_one_smul (inv_nonneg.mpr (P.size_pos nq).le),
    P.convolution_l1_eq m (projection_nonneg hp) (projection_nonneg hq),
    ← P.size_projection hp,← P.size_projection hq,mul_inv_cancel_right₀ (P.size_pos nq).ne'] at e
  exact e

end CatLib.FusionBialgebra
