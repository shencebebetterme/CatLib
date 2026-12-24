/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:31:35 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenCurve
public import CatLib.LinearAlgebra.TraceEntropy

/-! # Strictly positive spectral densities and their powers

Normalize the nonzero singular values in any positive reciprocal
exponent. Complex powers then give holomorphic interpolation
curves with controlled norm at every point of the closed strip.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset WeightedLp
open scoped Classical
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 550000

namespace WeightedLp
variable {I : Type*} [Fintype I] {w : I → ℝ}

structure Distribution (w : I → ℝ) where
  value : I → ℝ
  pos : ∀ i, 0 < value i
  total : ∑ i, w i * value i = 1

namespace Distribution
variable (D : Distribution w)

def power (z : ℂ) (i : I) : ℂ :=
  Complex.exp ((1+z) * ((Real.log (D.value i) / 2 : ℝ) : ℂ))

theorem power_real (r : ℝ) (i : I) :
    D.power r i = ((D.value i ^ ((1+r)/2) : ℝ) : ℂ) := by
  rw [power,Real.rpow_def_of_pos (D.pos i),Complex.ofReal_exp]
  push_cast
  congr 1
  ring

theorem power_one (i : I) : D.power 1 i = D.value i := by
  simpa using (show D.power (1:ℝ) i = (D.value i : ℂ) by rw [power_real]; norm_num)

theorem power_regular (i : I) : StripRegular (fun z => D.power z i) := by
  let r := Real.log (D.value i)/2
  have h := (StripRegular.const (Complex.exp r)).mul
    (StripRegular.exp (θ := 0) (by simp) r)
  simpa only [power,Complex.ofReal_zero,sub_zero,add_mul,one_mul,Complex.exp_add,r] using h

theorem power_bound (hw : ∀ i, 0 < w i)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) : lp w ((1+z.re)/2) (D.power z) ≤ 1 := by
  refine lp_le_one hw (by constructor <;> linarith [hz.1,hz.2])
    (d := D.value) ⟨fun i => (D.pos i).le,D.total.le⟩ (fun i => le_of_eq ?_)
  rw [power,Complex.norm_exp,Complex.mul_re,Complex.add_re,Complex.one_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Real.rpow_def_of_pos (D.pos i)]
  congr 1
  ring

def tangent (i : I) : ℂ := D.power 0 i * ((Real.log (D.value i)/2 : ℝ) : ℂ)

theorem power_deriv (i : I) : HasDerivAt (fun z => D.power z i) (D.tangent i) 0 := by
  simpa only [power,tangent,one_mul,id_eq] using
    (((hasDerivAt_id (0:ℂ)).const_add 1).mul_const ((Real.log (D.value i)/2 : ℝ) : ℂ)).cexp

end Distribution
end WeightedLp

namespace IsPositiveTrace
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]
    {a : ℝ} (ha : 0 < a) {x : A} (n : x ≠ 0)
local notation "D" => ht.expansion x
local notation "s" => ht.schatten

def spectralDistribution (ha : 0 < a) (n : x ≠ 0) :
    Distribution ((D).frame.mass t) where
  value i := ((D).value i / s a x) ^ a⁻¹
  pos i := Real.rpow_pos_of_pos (div_pos ((D).pos i) (ht.schatten_pos _ n)) _
  total := by
    have p := ht.schatten_pos a n
    have m := (D).frame.mass_pos ht
    let S := ∑ i, (D).frame.mass t i * (D).value i ^ a⁻¹
    have h : s a x = S ^ a := by
      simp only [schatten,lp,ite_eq_right ha.ne',SingularExpansion.norm_coeff,S]
    have l : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (m i).le
      (Real.rpow_nonneg ((D).pos i).le _)
    have q : (s a x)^a⁻¹ = S := by rw [h,Real.rpow_rpow_inv l ha.ne']
    simp only [Real.div_rpow ((D).pos _).le p.le,← mul_div_assoc,← sum_div]
    exact (congrArg (· / (s a x)^a⁻¹) q.symm).trans (div_self
      (Real.rpow_pos_of_pos p _).ne')

theorem spectral_value (i : (D).Index) :
    (ht.spectralDistribution ha n).value i ^ a = (D).value i / s a x :=
  Real.rpow_inv_rpow (div_pos ((D).pos i) (ht.schatten_pos a n)).le ha.ne'

theorem spectral_power :
    (ht.spectralDistribution ha n).power ((2*a-1 : ℝ) : ℂ) =
      (↑(s a x) : ℂ)⁻¹ • (D).coeff := by
  ext1 i
  rw [Distribution.power_real,show (1+(2*a-1))/2 = a by ring,
    ht.spectral_value ha n,Pi.smul_apply,smul_eq_mul,SingularExpansion.coeff,
    Complex.ofReal_div,div_eq_mul_inv,mul_comm]

end IsPositiveTrace
end CatLib
