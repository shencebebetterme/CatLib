/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:17:52 +08:00
-/
module

public import CatLib.FusionRing.Analysis.UncertaintyConstant
public import CatLib.FusionRing.Analysis.Renyi

/-! # Fourier regions with unrestricted canonical weights
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open Real Finset WeightedLp
open scoped Classical ComplexOrder
attribute [local irreducible] IsPositiveTrace.schatten IsPositiveTrace.size IsPositiveTrace.entropy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

variable {a b : ℝ}
local notation "μ" => Complex.re (P.integral 1)
local notation "K" => P.endpoint
local notation "s" => P.trace_positive.schatten

/-- The three affine exponents of formula (5) and the losses from the
smallest possible atom and the Hausdorff–Young endpoint. -/
def weightedConstant (a b : ℝ) : ℝ :=
  P.fourierConstant a b * K ^ max (max 0 (2*a-1)) (1-2*b)

theorem weightedConstant_pos (a b : ℝ) : 0 < P.weightedConstant a b :=
  mul_pos (P.fourierConstant_pos _ _) (Real.rpow_pos_of_pos P.endpoint_pos _)

theorem weightedConstant_eq (h : K = 1) (a b : ℝ) :
    P.weightedConstant a b = P.fourierConstant a b := by
  rw [weightedConstant,h,Real.one_rpow,mul_one]

theorem scaled_measure_ge_one (i : I) : 1 ≤ K ^ 2 * P.measure i := by
  rw [measure,← mul_pow]
  exact one_le_pow₀ ((P.fusionBasis.dimension_ge_one i).trans (P.dimension_le_endpoint i))

theorem weighted_embed (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (f : I → ℂ) :
    P.lpNorm b f ≤ μ ^ max 0 (b-a) * K ^ (2 * max 0 (a-b)) * P.lpNorm a f := by
  rcases le_total b a with k | k
  · rw [max_eq_left (sub_nonpos.mpr k),max_eq_right (sub_nonneg.mpr k),Real.rpow_zero,one_mul,
      Real.rpow_mul P.endpoint_pos.le,Real.rpow_two]
    have v := lp_le_of_atoms (w := fun i => K ^ 2 * P.measure i) P.scaled_measure_ge_one hb k f
    have p := pow_pos P.endpoint_pos 2
    rw [lp_scale P.measure_pos p.le,lp_scale P.measure_pos p.le] at v
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p b)
    rwa [← mul_assoc,← Real.rpow_add p,add_sub_cancel]
  rw [max_eq_right (sub_nonneg.mpr k),max_eq_left (sub_nonpos.mpr k),mul_zero,Real.rpow_zero,
    mul_one,← P.function_norm ha,← P.function_norm hb]
  exact P.integral_positive.schatten_embed ha.1 hb.2 k f

theorem weightedConstant_split (a b : ℝ) :
    P.weightedConstant a b = μ ^ max 0 (b-(1-max a (1/2))) *
      K ^ (2 * max 0 (1-max a (1/2)-b)) * K ^ (2*max a (1/2)-1) := by
  rw [mul_assoc,← Real.rpow_add P.endpoint_pos,weightedConstant,fourierConstant]
  congr 2
  · rw [max_assoc]
    rcases le_total a (1/2) with h|h
    · rw [max_eq_right h,max_eq_right (show a+b-1 ≤ b-1/2 by linarith)]
      congr 1
      ring
    rw [max_eq_left h,max_eq_left (show b-1/2 ≤ a+b-1 by linarith)]
    congr 1
    ring
  · have e : max 0 (2*a-1) = 2*max a (1/2)-1 := by
      rcases le_total a (1/2) with h|h
      · rw [max_eq_right h,max_eq_left (by linarith)]; ring
      rw [max_eq_left h,max_eq_right (by linarith)]
    rw [e]
    rcases le_total (1-max a (1/2)-b) 0 with h|h
    · rw [max_eq_left h,max_eq_left (by linarith)]; ring
    rw [max_eq_right h,max_eq_right (by linarith)]; ring

variable [FiniteDimensional ℂ A]

theorem weighted_upper (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (x : A) : P.lpNorm b (P.dualFourier x) ≤ P.weightedConstant a b * s a x := by
  let r := max a (1/2)
  have h1 : r ≤ 1 := max_le ha.2 (by norm_num)
  have h2 : a ≤ r := le_max_left _ _
  have u := P.trace_positive.schatten_embed ha.1 h1 h2 x
  rw [P.trace_one,Complex.one_re,Real.one_rpow,one_mul] at u
  have v := P.dual_hausdorff_young_bound P.endpoint_pos.le P.endpoint_bound
    (a := r) ⟨le_max_right _ _,h1⟩ x
  rw [P.weightedConstant_split, mul_assoc (_ * _)]
  exact (P.weighted_embed (compl_mem ⟨ha.1.trans h2,h1⟩) hb _).trans
    (mul_le_mul_of_nonneg_left (v.trans (mul_le_mul_of_nonneg_left u
      (Real.rpow_nonneg P.endpoint_pos.le _)))
      (mul_nonneg (Real.rpow_nonneg (Complex.pos_iff.mp P.mass_pos).1.le _)
        (Real.rpow_nonneg P.endpoint_pos.le _)))

theorem weighted_bounds (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (x : A) :
    (P.weightedConstant (1-a) (1-b))⁻¹ * s a x ≤ P.lpNorm b (P.dualFourier x) ∧
      P.lpNorm b (P.dualFourier x) ≤ P.weightedConstant a b * s a x := by
  refine ⟨(inv_mul_le_iff₀ (P.weightedConstant_pos _ _)).mpr ?_,P.weighted_upper ha hb x⟩
  apply P.trace_positive.schatten_le ha (mul_nonneg (P.weightedConstant_pos _ _).le
    (lp_nonneg P.measure_pos _ _))
  intro y hy
  rw [← P.dualFourier_plancherel,mul_comm (P.weightedConstant _ _)]
  have k := P.integral_positive.holder hb (P.dualFourier x) (P.dualFourier y)
  rw [P.function_norm hb,P.function_norm (compl_mem hb)] at k
  exact k.trans (mul_le_mul_of_nonneg_left
    ((P.weighted_upper (compl_mem ha) (compl_mem hb) y).trans
      (mul_le_of_le_one_right (P.weightedConstant_pos _ _).le hy)) (lp_nonneg P.measure_pos _ _))

theorem weighted_renyi (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {x : I → ℂ} (nx : P.lpNorm (1/2) x = 1) :
    -log (P.weightedConstant a b) ≤
      (a-1/2) * P.trace_positive.renyi a (P.fourier x) + (1/2-b) * P.integral_positive.renyi b x := by
  have k := (P.function_norm (a := 1/2) (by norm_num) x).trans nx
  have n : x ≠ 0 := fun e => zero_ne_one
    ((P.integral_positive.schatten_zero (a := 1/2) (by norm_num)).symm.trans (e ▸ k))
  rw [show 1/2-b = -(b-1/2) by ring,neg_mul,← sub_eq_add_neg,
    P.integral_positive.renyi_weighted b k,
    P.trace_positive.renyi_weighted a ((P.fourier_two x).trans nx),P.function_norm hb]
  have h := P.weighted_upper ha hb (P.fourier x)
  rw [P.dualFourier_norm,LinearEquiv.symm_apply_apply] at h
  have u := Real.log_le_log (lp_pos P.measure_pos b n) h
  rw [Real.log_mul (P.weightedConstant_pos _ _).ne'
    (P.trace_positive.schatten_pos _ ((map_ne_zero_iff _ P.fourier.injective).mpr n)).ne'] at u
  rw [lpNorm]
  linarith

end CatLib.FusionBialgebra
