/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:55:11 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Arithmetic
public import Mathlib.Data.Nat.Sqrt

/-! # Integer traces of the intermediate eigenvalues -/

@[expose] public section
namespace CatLib.IsNearIntegralAt.Spectrum
open Finset

/-- The quadratic field restricts the possible values of λ + λ⁻¹ − 2
strictly between zero and M = m²N. -/
def candidates (M : ℤ) : Finset ℤ :=
  (Ioo 0 M).filter fun k =>
    let t := (M*(M+4)*k*(k+4)).toNat
    Nat.sqrt t ^ 2 = t

theorem candidate_of_trace {M k a b c : ℤ}
    (lo : 0 < k) (hi : k < M) (nz : a ≠ 0)
    (eq : M*(k+4)*(c-b)^2 = k*(M+4)*a^2) : k ∈ candidates M := by
  have sq : M*(M+4)*k*(k+4) * a^2 = (M*(k+4)*(c-b))^2 := by
    linear_combination -M*(k+4)*eq
  have q : (a : ℚ) ≠ 0 := by exact_mod_cast nz
  have rat : (((M*(k+4)*(c-b) : ℤ) : ℚ)/a)^2 = ((M*(M+4)*k*(k+4) : ℤ) : ℚ) := by
    rw [div_pow,div_eq_iff (pow_ne_zero 2 q)]
    exact_mod_cast sq.symm
  have int : IsIntegral ℤ (((M*(k+4)*(c-b) : ℤ) : ℚ)/a) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [rat]
    exact isIntegral_intCast _
  obtain ⟨z,w⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  rw [← w] at rat
  change (z : ℚ)^2 = ((M*(M+4)*k*(k+4) : ℤ) : ℚ) at rat
  have zz : z^2 = M*(M+4)*k*(k+4) := by exact_mod_cast rat
  refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,?_⟩
  dsimp only
  rw [← zz,show (z^2).toNat = z.natAbs^2 by
    rw [← Int.natAbs_pow]; have hp := sq_nonneg z; omega ,Nat.sqrt_eq']

set_option maxHeartbeats 600000
theorem intermediate {m N a b c : ℤ} {x d e L : ℂ}
    (np : 0 < N) (bp : 0 < b) (cp : 0 < c) (ne : b ≠ c) (bc : b+c = m*a)
    (l : L ≠ 0) (q : x^2 = N*L)
    (dd : d = a+b*x) (ee : e = a+c*x)
    (pair : d*e = L*((a^2+N*b*c : ℤ) : ℂ))
    (il : IsIntegral ℤ (e/d)) (ir : IsIntegral ℤ (d/e)) :
    ∃ k ∈ candidates (m^2*N), (e/d)^2 - ((k : ℂ)+2)*(e/d)+1 = 0 := by
  let Q := a^2+N*b*c
  have qp : 0 < Q := by unfold Q; positivity
  have nq : (Q : ℂ) ≠ 0 := by exact_mod_cast qp.ne'
  obtain ⟨nd,net⟩ := mul_ne_zero_iff.mp (pair.trans_ne (mul_ne_zero l nq))
  have diff : (e-d)^2 = L*((N*(c-b)^2 : ℤ) : ℂ) := by
    rw [dd,ee]
    push_cast
    linear_combination ((c : ℂ)-b)^2*q
  have val : e/d+d/e-2 = ((N*(c-b)^2 : ℤ) : ℂ)/Q := by
    calc
      _ = (e-d)^2 / (d*e) := by field_simp; ring
      _ = _ := by rw [diff,pair]; exact mul_div_mul_left _ _ l
  obtain ⟨k,hk⟩ := dvd_cast qp.ne' (show IsIntegral ℤ (((N*(c-b)^2 : ℤ) : ℂ) / Q) by
    rw [← val]
    exact (il.add ir).sub (by exact_mod_cast (show IsIntegral ℤ ((2:ℤ):ℂ) from isIntegral_intCast _)))
  have low : 0 < k := pos_of_mul_pos_right
    (hk ▸ mul_pos np (sq_pos_of_ne_zero (sub_ne_zero.mpr ne.symm)) : 0 < Q*k) qp.le
  have high : k < m^2*N := by
    apply lt_of_mul_lt_mul_left _ qp.le
    rw [← hk]
    have hpos : 0 < N*b*c*(m^2*N+4) := by positivity
    unfold Q
    linear_combination hpos + N*(b+c+m*a)*bc
  refine ⟨k,candidate_of_trace (a:=b+c) (b:=b) (c:=c) low high (by omega) ?_,?_⟩
  · unfold Q at hk
    have t : (b+c)^2 = m^2*a^2 := by rw [bc,mul_pow]
    rw [t]
    linear_combination 4*m^2*hk + m^2*N*k*t
  · rw [hk,Int.cast_mul,mul_div_cancel_left₀ _ nq] at val
    field_simp at val ⊢
    linear_combination val

end CatLib.IsNearIntegralAt.Spectrum
