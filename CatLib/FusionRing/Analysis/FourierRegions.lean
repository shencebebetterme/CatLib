/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:24:12 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FourierInterpolation
public import CatLib.FusionRing.Analysis.DualJones
public import CatLib.LinearAlgebra.SchattenEmbedding

/-! # The Fourier bounds in the three regions

Liu–Palcoux–Wu, formula (5) and Theorem 4.6. Exponents are
reciprocals. The converse inequality uses the constant at the
*conjugate* exponents. See `TwoPoint.lower_bound_fails` for
the obstruction to using the original exponents twice.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
open WeightedLp
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 550000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A) {a b : ℝ}
local notation "μ" => Complex.re (P.integral 1)
local notation "s" => P.trace_positive.schatten

/-- Formula (5), expressed by the maximum of the three affine exponents. -/
def fourierConstant (a b : ℝ) : ℝ := μ ^ max (max 0 (a+b-1)) (b-1/2)

theorem fourierConstant_pos (a b : ℝ) : 0 < P.fourierConstant a b :=
  Real.rpow_pos_of_pos (Complex.pos_iff.mp P.mass_pos).1 _

theorem fourierConstant_free (h : a+b ≤ 1) (hb : b ≤ 1/2) :
    P.fourierConstant a b = 1 := by
  rw [fourierConstant,max_eq_left (sub_nonpos.mpr h),max_eq_left (sub_nonpos.mpr hb),
    Real.rpow_zero]

theorem fourierConstant_large (ha : 1/2 ≤ a) (h : 1 ≤ a+b) :
    P.fourierConstant a b = μ ^ (a+b-1) := by
  rw [fourierConstant,max_eq_right (sub_nonneg.mpr h),max_eq_left (by linarith)]

theorem fourierConstant_mixed (ha : a ≤ 1/2) (hb : 1/2 ≤ b) :
    P.fourierConstant a b = μ ^ (b-1/2) := by
  rw [fourierConstant,max_eq_right (max_le (sub_nonneg.mpr hb) (by linarith))]

variable [FiniteDimensional ℂ A]

theorem measure_ge_one (h : P.transform.Bound 1) (i : I) : 1 ≤ P.measure i := by
  have c := (P.fourier_bound_iff _).mp h i
  rw [one_mul] at c
  exact one_le_pow₀ ((P.fusionBasis.dimension_ge_one i).trans c)

theorem lpNorm_embed (h : P.transform.Bound 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (f : I → ℂ) :
    P.lpNorm b f ≤ μ ^ max 0 (b-a) * P.lpNorm a f := by
  rcases le_total b a with k | k
  · rw [max_eq_left (sub_nonpos.mpr k),Real.rpow_zero,one_mul]
    exact lp_le_of_atoms (P.measure_ge_one h) hb k f
  rw [max_eq_right (sub_nonneg.mpr k),← P.function_norm ha,← P.function_norm hb]
  exact P.integral_positive.schatten_embed ha.1 hb.2 k f

theorem dualFourier_upper (h : P.transform.Bound 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (x : A) :
    P.lpNorm b (P.dualFourier x) ≤ P.fourierConstant a b * s a x := by
  rcases le_total (1/2) a with k | k
  · have u := P.dual_hausdorff_young_bound zero_le_one h ⟨k,ha.2⟩ x
    rw [Real.one_rpow,one_mul] at u
    have r := P.lpNorm_embed h (compl_mem ha) hb (P.dualFourier x)
    rw [show b-(1-a) = a+b-1 by ring] at r
    rw [fourierConstant,max_eq_left (show b-1/2 ≤ max 0 (a+b-1) from
      le_max_of_le_right (by linarith))]
    exact r.trans (mul_le_mul_of_nonneg_left u (Real.rpow_nonneg
      (Complex.pos_iff.mp P.mass_pos).1.le _))
  have u := P.trace_positive.schatten_embed ha.1 (by norm_num : (1:ℝ)/2 ≤ 1) k x
  rw [P.trace_one,Complex.one_re,Real.one_rpow,one_mul] at u
  have r := P.lpNorm_embed h (a := 1/2) (by constructor <;> norm_num) hb (P.dualFourier x)
  rw [P.dualFourier_two] at r
  rw [fourierConstant,max_assoc,max_eq_right (show a+b-1 ≤ b-1/2 by linarith)]
  exact r.trans (mul_le_mul_of_nonneg_left u (Real.rpow_nonneg
    (Complex.pos_iff.mp P.mass_pos).1.le _))

theorem dualFourier_lower (h : P.transform.Bound 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (x : A) :
    s a x ≤ P.fourierConstant (1-a) (1-b) * P.lpNorm b (P.dualFourier x) := by
  apply P.trace_positive.schatten_le ha (mul_nonneg (P.fourierConstant_pos _ _).le
    (lp_nonneg P.measure_pos _ _))
  intro y hy
  rw [← P.dualFourier_plancherel,mul_comm (P.fourierConstant _ _)]
  have k := P.integral_positive.holder hb (P.dualFourier x) (P.dualFourier y)
  rw [P.function_norm hb,P.function_norm (compl_mem hb)] at k
  exact k.trans (mul_le_mul_of_nonneg_left
    ((P.dualFourier_upper h (compl_mem ha) (compl_mem hb) y).trans
      (mul_le_of_le_one_right (P.fourierConstant_pos _ _).le hy)) (lp_nonneg P.measure_pos _ _))

theorem dualFourier_bounds (m : P.weights.Multiplicative)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (x : A) :
    (P.fourierConstant (1-a) (1-b))⁻¹ * s a x ≤ P.lpNorm b (P.dualFourier x) ∧
      P.lpNorm b (P.dualFourier x) ≤ P.fourierConstant a b * s a x :=
  ⟨(inv_mul_le_iff₀ (P.fourierConstant_pos _ _)).mpr
    (P.dualFourier_lower (P.bound_of_multiplicative m) ha hb x),
    P.dualFourier_upper (P.bound_of_multiplicative m) ha hb x⟩

end CatLib.FusionBialgebra
