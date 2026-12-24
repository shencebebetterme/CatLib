/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:05:34 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceComparison
public import CatLib.LinearAlgebra.Modulus
public import CatLib.LinearAlgebra.SpectralDistribution

/-! # Normalized powers of the modulus

With reciprocal exponent `a = 1/p`, the operator `normDensity a x` is
`(|x| / ‖x‖ₚ) ^ p`. Compute its trace and its power `a` in the full
resolution of the modulus.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open Finset WeightedLp
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]
  {x y : A} {a b : ℝ}
local notation "s" => ht.schatten
attribute [local irreducible] schatten

def densityValue (a : ℝ) (x : A) (i : Option (ht.expansion x).Index) :=
  (ht.singularValue x i / s a x) ^ a⁻¹

def normDensity (a : ℝ) (x : A) := ht.absApply x (fun r => (r / s a x) ^ a⁻¹)

theorem densityValue_nonneg (a : ℝ) (x : A) (i : Option (ht.expansion x).Index) :
    0 ≤ ht.densityValue a x i := Real.rpow_nonneg
      (div_nonneg (ht.singularValue_mem x i).1 (ht.schatten_nonneg a x)) _

theorem normDensity_positive (a : ℝ) (x : A) : IsStarSquare (ht.normDensity a x) :=
  (ht.expansion x).frame.resolution.diag_positive (ht.densityValue_nonneg a x)

theorem normDensity_trace (ha : 0 < a) (n : x ≠ 0) : (t (ht.normDensity a x)).re = 1 := by
  change (t ((ht.expansion x).frame.resolution.diag (ht.densityValue a x))).re = 1
  rw [ProjectionFamily.trace_diag,Fintype.sum_option]
  have z : ht.densityValue a x none = 0 :=
    (congrArg (· ^ a⁻¹) (zero_div (s a x))).trans (Real.zero_rpow (inv_ne_zero ha.ne'))
  rw [z,mul_zero,zero_add]
  exact (ht.spectralDistribution ha n).total

theorem density_power (ha : 0 < a) (x : A) :
    (ht.expansion x).frame.resolution.diag (fun i => ht.densityValue a x i ^ a) =
    (s a x : ℂ)⁻¹ • ht.modulus x := by
  rw [modulus,absApply,ProjectionFamily.diag,ProjectionFamily.diag,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [densityValue,Real.rpow_inv_rpow (div_nonneg (ht.singularValue_mem x i).1
    (ht.schatten_nonneg _ _)) ha.ne',Complex.ofReal_div,div_eq_mul_inv,
    mul_comm,smul_smul,id_eq]

theorem trace_density_iff (ha : 0 < a) (hb : 0 < b) (h : a+b = 1)
    (nx : x ≠ 0) (ny : y ≠ 0) :
    (t (ht.modulus x * ht.modulus y)).re = s a x * s b y ↔
      ht.normDensity a x = ht.normDensity b y := by
  have k := (ht.expansion x).frame.resolution.trace_amgm_iff (ht.expansion y).frame.resolution ht ha hb h
    (ht.densityValue_nonneg a x) (ht.densityValue_nonneg b y)
  rw [ht.density_power ha,ht.density_power hb,smul_mul_assoc,mul_smul_comm,
    smul_smul,← mul_inv,← Complex.ofReal_mul,map_smul,smul_eq_mul,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at k
  change (s a x * s b y)⁻¹ * (t (ht.modulus x * ht.modulus y)).re =
    a * (t (ht.normDensity a x)).re + b * (t (ht.normDensity b y)).re ↔
    ht.normDensity a x = ht.normDensity b y at k
  rwa [ht.normDensity_trace ha nx,ht.normDensity_trace hb ny,mul_one,mul_one,h,
    ← div_eq_inv_mul,div_eq_one_iff_eq (mul_pos (ht.schatten_pos a nx) (ht.schatten_pos b ny)).ne'] at k

end CatLib.IsPositiveTrace
