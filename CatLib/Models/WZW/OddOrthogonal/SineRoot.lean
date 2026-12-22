/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:41:54 +08:00
-/
module

public import CatLib.Models.WZW.Fields.QuantumInteger
public import CatLib.Modular.WZW.OddOrthogonal.Substitution
public import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-! # Recovering the square root of an odd modulus from its sine factors -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n t b l : ℕ}


theorem sine_norm (m a : ℕ) :
    ((2*sin (a*π/m) : ℝ) : ℂ)^2 = (1-zeta m ^ a)*(1-(zeta m^a)⁻¹) := by
  have e := congrArg (fun x : ℂ => x^2) (sin_difference m a)
  rw [mul_pow,mul_pow,Complex.I_sq,sub_sq,inv_pow,← pow_mul,mul_comm a,pow_mul,
    zeta_multiple 2 m (by decide)] at e
  have z : zeta (2*m)^a ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have y : zeta m ^ a ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  rw [mul_assoc (2:ℂ),mul_inv_cancel₀ z] at e
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination -e - (mul_inv_cancel₀ y)

theorem sine_square {m : ℕ} (len : n = m+m+1) :
    (∏ j ∈ range m, 2*sin ((↑(j+1:ℕ))*π/n))^2 = (n:ℝ) := by
  subst n
  have h : IsPrimitiveRoot (zeta (m+m+1)) (m+m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have e := h.prod_one_sub_pow_eq_order
  rw [prod_range_add,← prod_range_reflect (fun j => 1-zeta (m+m+1)^(m+j+1)) m] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_prod,← prod_pow]
  simp_rw [sine_norm]
  rw [prod_mul_distrib,Complex.ofReal_natCast,Nat.cast_succ,← e]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  congr 1
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add,show m+(m-1-j)+1+(j+1) = m+m+1 by omega,h.pow_eq_one]

theorem sine_root {m : ℕ} (len : n = m+m+1) :
    ∏ j ∈ range m, 2*sin ((↑(j+1:ℕ))*π/n) = √n := by
  conv => rhs; rw [← sine_square len]
  rw [Real.sqrt_sq]
  apply le_of_lt
  apply prod_pos
  intro j hj
  apply mul_pos (by norm_num)
  have := mem_range.mp hj
  have hn : 0 < n := by omega
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity),mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast (show j+1 < n by omega)) Real.pi_pos

theorem substitute_root (hn : 2 ≤ n) (σ : ℂ ≃+* ℂ)
    (e : b%4 = 1) (h : onRoots σ n (b+8*n)) (j : ℕ) :
    σ (sin ((j:ℝ)*π/n) : ℂ) = (sin (π*(b*j)/n) : ℂ) := by
  have eq : sine n (8*j) = sin ((j:ℝ)*π/n) := by
    unfold sine
    push_cast
    congr 1
    field_simp
  rw [← eq,substitute hn σ (by omega) h]
  apply congrArg Complex.ofReal
  unfold sine
  push_cast
  rw [show π*((b+8*(n:ℝ))*(8*j))/(8*n) = π*(b*j)/n + ↑(4*j:ℕ)*(2*π) by
    push_cast; field_simp; ring,Real.sin_add_nat_mul_two_pi]

end CatLib.WZW.TypeB
