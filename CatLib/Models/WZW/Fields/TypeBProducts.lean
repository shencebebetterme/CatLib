/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:59:38 +08:00
-/
module

public import CatLib.Models.WZW.Fields.RootProducts

/-! # Odd exponents in the low-level type B spinor products -/

@[expose] public section
namespace CatLib.WZW
open Finset Polynomial

variable {z : ℂ} {n : ℕ}

theorem spin_even_product (hn : 0 < n) (h : IsPrimitiveRoot z (2*(2*n))) :
    ∏ j ∈ range n, ((1+z^(2*j+1)) * (1+(z^(2*j+1))⁻¹)) = 2 := by
  have sq : IsPrimitiveRoot (z^2) (2*n) := h.pow (by omega) rfl
  have neg : (-z)^(2*n) = -1 := by
    rw [(even_two_mul _).neg_pow]
    exact (h.pow (by omega) (by omega : 2*(2*n) = 2*n*2)).eq_neg_one_of_two_right
  have e := X_pow_sub_C_eq_prod sq (by omega) neg
  apply_fun Polynomial.eval 1 at e
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_C,one_pow,mul_neg,sub_neg_eq_add,
    one_add_one_eq_two,← pow_mul,← pow_succ] at e
  rw [two_mul n,prod_range_add,← prod_range_reflect (fun j => 1+z^(2*(n+j)+1)) n] at e
  rw [prod_mul_distrib]
  refine Eq.trans ?_ e.symm
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  congr 1
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add,show 2*(n+(n-1-j))+1+(2*j+1) = 2*(2*n) by omega,h.pow_eq_one]

theorem spin_odd_product (h : IsPrimitiveRoot z (2*(2*n+1))) :
    ∏ j ∈ range n, ((1+z^(2*j+1)) * (1+(z^(2*j+1))⁻¹)) = 2*n+1 := by
  have sq : IsPrimitiveRoot (z^2) (n+n+1) := h.pow (by omega) (by omega)
  have neg : z^(2*n+1) = -1 :=
    (h.pow (by omega) (by omega : 2*(2*n+1) = (2*n+1)*2)).eq_neg_one_of_two_right
  have e := sq.prod_one_sub_pow_eq_order
  rw [prod_range_add,← prod_range_reflect (fun j => 1-(z^2)^(j+1)) n,
    Nat.cast_add,← two_mul] at e
  rw [prod_mul_distrib,mul_comm]
  refine Eq.trans ?_ e
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [← pow_mul,sub_eq_add_neg]
    congr 1
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [neg_mul,← pow_add,show 2*(n-1-j+1)+(2*j+1) = 2*n+1 by omega,neg,neg_neg]
  refine prod_congr rfl fun j _ => ?_
  rw [← pow_mul,show 2*(n+j+1) = 2*n+1+(2*j+1) by omega,
    pow_add z (2*n+1),neg,neg_one_mul,sub_neg_eq_add]

end CatLib.WZW
