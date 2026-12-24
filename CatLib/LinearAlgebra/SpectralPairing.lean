/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:33:32 +08:00
-/
module

public import CatLib.LinearAlgebra.SpectralDistribution

/-! # Pairing a singular expansion with complex powers

The conjugate power realizes the dual Schatten norm. The derivative
at reciprocal exponent `1/2` gives the entropy, with an explicit
correction for vectors of arbitrary Hilbert–Schmidt norm.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open Finset WeightedLp Real
open scoped Classical
attribute [local irreducible] schatten
set_option maxHeartbeats 650000
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]
    {a : ℝ} (ha : 0 < a) {x : A} (n : x ≠ 0)
local notation "D" => ht.expansion x
local notation "s" => ht.schatten
local notation "N" => ht.schatten (1/2) x

theorem spectral_dual :
    (∑ i, ((D).frame.mass t i : ℂ) * (D).value i *
      (ht.spectralDistribution ha n).power ((1-2*a : ℝ) : ℂ) i) = ↑(s a x) := by
  let d := ht.spectralDistribution ha n
  conv_rhs => rw [← mul_one (s a x),← d.total,mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Distribution.power_real,show (1+(1-2*a))/2 = 1-a by ring]
  have k : d.value i ^ a * s a x = (D).value i :=
    (eq_div_iff (ht.schatten_pos _ n).ne').mp (ht.spectral_value ha n i)
  have w : d.value i ^ a * d.value i ^ (1-a) = d.value i := by
    rw [← rpow_add (d.pos i),add_sub_cancel,Real.rpow_one]
  rw [← k,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]
  change _ * _ * Complex.ofReal (d.value i ^ (1-a)) = _
  conv_rhs => rw [← w,Complex.ofReal_mul]
  ring

def squareDistribution (n : x ≠ 0) : Distribution ((D).frame.mass t) :=
  ht.spectralDistribution (a := 1/2) (by norm_num) n

theorem square_power :
    (ht.squareDistribution n).power 0 = (N : ℂ)⁻¹ • (D).coeff := by
  have k := ht.spectral_power (a := 1/2) (by norm_num) n
  rw [show 2*((1:ℝ)/2)-1=0 by norm_num,Complex.ofReal_zero] at k
  exact k

theorem square_value (i : (D).Index) :
    (ht.squareDistribution n).value i = ((D).value i / N)^2 := by
  simp only [squareDistribution,spectralDistribution,one_div,inv_inv,rpow_two]

theorem square_tangent :
    (∑ i, ((D).frame.mass t i : ℂ) * (D).value i * (ht.squareDistribution n).tangent i) =
      Complex.ofReal ((-ht.entropy x / 2 - N^2 * log N) / N) := by
  have p := ht.schatten_pos (1/2) n
  have e : N^2 = ∑ i, (D).frame.mass t i * (D).value i ^ 2 := ht.schatten_two_sum x
  conv_rhs =>
    rw [entropy,neg_neg,e,sum_div,sum_mul,← sum_sub_distrib,sum_div,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Distribution.tangent,ht.square_power n,Pi.smul_apply,smul_eq_mul,SingularExpansion.coeff,
    ht.square_value n i,log_pow,log_div ((D).pos i).ne' p.ne',log_pow]
  push_cast
  ring

end CatLib.IsPositiveTrace
