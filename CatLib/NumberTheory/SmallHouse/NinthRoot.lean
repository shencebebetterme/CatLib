/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:13:21 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Triangle

/-! # A third-turn action on a root of unity forces order divisible by nine -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {m : ℕ} {z u : ℂ}

theorem torsion_norm (root : IsOfFinOrder z) (σ : Aut) : ‖σ z‖ = 1 := by
  obtain ⟨j,hj,e⟩ := isOfFinOrder_iff_pow_eq_one.mp root
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,e,map_one]) hj.ne'

theorem nine_dvd (root : IsOfFinOrder z) (prim : IsPrimitiveRoot u 3)
    (hd : 3 ∣ m) (τ : Aut) (fix : ∀ w ∈ R m, τ w = w) (move : τ z = u*z) :
    9 ∣ orderOf z := by
  have nz : z ≠ 0 := norm_ne_zero_iff.mp ((torsion_norm root (AlgEquiv.refl)).trans_ne one_ne_zero)
  have d (k : ℕ) (h : τ (z^k) = z^k) : 3 ∣ k := by
    rw [map_pow,move,mul_pow] at h
    exact (prim.pow_eq_one_iff_dvd k).mp
      (mul_right_cancel₀ (pow_ne_zero _ nz) (h.trans (one_mul _).symm))
  obtain ⟨j,e⟩ := d (orderOf z) (by rw [pow_orderOf_eq_one,map_one])
  have r : z^j ∈ R 3 := root_mem (by rw [← pow_mul,Nat.mul_comm,← e,pow_orderOf_eq_one])
  have f := d j (fix _ (ring_mono hd r))
  omega

/-- A root of order at least nine has a conjugate with a large positive
projection. This also applies after a change of sign. -/
theorem ninth_large (root : IsOfFinOrder z) (dvd : 9 ∣ orderOf z) :
    ∃ σ : Aut, 76/33 < ‖σ (1+(z+conj z))‖ := by
  let n := orderOf z
  have np : 0 < n := orderOf_pos_iff.mpr root
  have lb : (9:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_dvd np dvd)
  let ζ := Complex.exp (2*Real.pi*Complex.I/n)
  have p : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n np.ne'
  have q : IsPrimitiveRoot z n := IsPrimitiveRoot.orderOf z
  obtain ⟨σ,h⟩ := exists_complex_lift_of_minpoly_root (q.isIntegral np)
    (show aeval ζ (minpoly ℤ z) = 0 by
      rw [← cyclotomic_eq_minpoly q np,cyclotomic_eq_minpoly p np]
      exact minpoly.aeval ..)
  have r : ζ.re = Real.cos (2*Real.pi/n) := by
    have e : ζ = Complex.exp (((2*Real.pi/n:ℝ):ℂ)*Complex.I) := by
      unfold ζ
      push_cast
      ring_nf
    rw [e,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
      mul_zero,zero_mul,sub_zero,add_zero]
  have big : 2/3 < ζ.re := by
    rw [r]
    refine lt_of_lt_of_le ?_ (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos] : Real.pi/4 ≤ Real.pi) ?_)
    · rw [Real.cos_pi_div_four]
      nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    · rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
      nlinarith [Real.pi_pos]
  refine ⟨σ,lt_of_lt_of_le ?_ (Complex.re_le_norm _)⟩
  have l : z ∈ R n := root_mem q.pow_eq_one
  rw [map_add,map_add,map_one,← conj_comm np l,h,Complex.add_re,Complex.one_re,
    Complex.add_re,Complex.conj_re]
  linarith

end CatLib.CyclotomicMean
