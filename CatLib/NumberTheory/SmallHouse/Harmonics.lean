/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:01:17 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Peak

/-! # Low moments of a real Fourier mode -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {u v a b : ℂ} {p : ℕ}

def tone (u a : ℂ) (k : ℕ) := 2 * (u^k*a).re

theorem tone_mul (u v a b : ℂ) (k : ℕ) :
    tone u a k * tone v b k =
      tone (u*v) (a*b) k + tone (u*conj v) (a*conj b) k := by
  have e (x y : ℂ) : 2*x.re*(2*y.re) = 2*(x*y).re+2*(x*conj y).re := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  simp only [tone,e,map_mul,map_pow,mul_pow]
  ring_nf

theorem tone_square (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (k : ℕ) :
    tone u a k ^ 2 = tone (u^2) (a^2) k + 2 := by
  rw [sq,tone_mul,← sq,← sq,Complex.mul_conj,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hu,ha]
  simp [tone]

theorem tone_cube (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (k : ℕ) :
    tone u a k ^ 3 = tone (u^3) (a^3) k + 3*tone u a k := by
  have e {x : ℂ} (h : ‖x‖ = 1) : x^2*conj x = x := by
    rw [sq,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    simp
  rw [pow_succ,tone_square hu ha,add_mul,tone_mul,← pow_succ,← pow_succ,e hu,e ha]
  ring

theorem tone_sum (hu : u^p = 1) (a : ℂ) :
    ∑ k ∈ range p, tone u a k = if u = 1 then p*(2*a.re) else 0 := by
  split
  · rename_i h
    simp [tone,h]
  rename_i ne
  have h : ∑ k ∈ range p, u^k = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    rw [geom_sum_mul,hu,sub_self,zero_mul]
  simp only [tone,← mul_sum,← Complex.re_sum,← sum_mul,h,zero_mul,Complex.zero_re,mul_zero]

theorem inner (hp : 0 < p) (hu : u^p = 1) (hv : v^p = 1) (a b : ℂ) :
    ∑ k ∈ range p, tone u a k * tone v b k =
      (if u*v = 1 then p*(2*(a*b).re) else 0) +
      (if u = v then p*(2*(a*conj b).re) else 0) := by
  have vn := Complex.norm_eq_one_of_pow_eq_one hv hp.ne'
  have h : u*conj v = 1 ↔ u = v := by
    rw [← Complex.inv_eq_conj vn,← div_eq_mul_inv,div_eq_one_iff_eq]
    exact norm_ne_zero_iff.mp (vn ▸ one_ne_zero)
  have l : (u*conj v)^p = 1 := by rw [mul_pow,← map_pow,hu,hv,map_one,one_mul]
  simp_rw [tone_mul]
  rw [sum_add_distrib,tone_sum (by rw [mul_pow,hu,hv,mul_one] : (u*v)^p = 1),tone_sum l,if_congr h rfl rfl]

theorem tone_second (hu : IsPrimitiveRoot u p) (hp : 2 < p) (ha : ‖a‖ = 1) :
    ∑ k ∈ range p, tone u a k ^ 2 = 2*p := by
  have r : (u^2)^p = 1 := by rw [pow_right_comm,hu.pow_eq_one,one_pow]
  have n := Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one (by omega)
  simp_rw [tone_square n ha]
  rw [sum_add_distrib,tone_sum r,ite_eq_right (hu.pow_ne_one_of_pos_of_lt (by decide) hp),
    sum_const,card_range,nsmul_eq_mul]
  ring

theorem tone_fourth (hu : IsPrimitiveRoot u p) (hp : 4 < p) (ha : ‖a‖ = 1) :
    ∑ k ∈ range p, tone u a k ^ 4 = 6*p := by
  have r (d : ℕ) : (u^d)^p = 1 := by rw [pow_right_comm,hu.pow_eq_one,one_pow]
  have n := Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one (by omega)
  have t (k : ℕ) : tone u a k ^4 =
      tone (u^4) (a^4) k + 4*tone (u^2) (a^2) k + 6 := by
    rw [show tone u a k ^4 = (tone u a k ^2)^2 by ring,tone_square n ha,add_sq,
      tone_square (by simp [n] : ‖u^2‖ = 1) (by simp [ha] : ‖a^2‖ = 1),
      ← pow_mul,← pow_mul]
    norm_num
    ring
  simp_rw [t]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,tone_sum (r 4),tone_sum (r 2),
    ite_eq_right (hu.pow_ne_one_of_pos_of_lt (by decide) hp),
    ite_eq_right (hu.pow_ne_one_of_pos_of_lt (by decide) (by omega : 2 < p)),
    sum_const,card_range,nsmul_eq_mul]
  ring

end CatLib.CyclotomicMean.Harmonic
