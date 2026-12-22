/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:51:38 +08:00
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Analysis.Complex.Basic

/-! # Half products of conjugate roots of unity -/

@[expose] public section
namespace CatLib.WZW
open Finset

variable {z : ℂ} {m : ℕ}

theorem odd_product (h : IsPrimitiveRoot z (m+m+1)) :
    ∏ j ∈ range m, ((1+z^(j+1)) * (1+(z^(j+1))⁻¹)) = 1 := by
  have sq := (h.pow_of_coprime 2 (Nat.coprime_two_left.mpr ⟨m,by omega⟩)).prod_one_sub_pow_eq_order
  have e : ∏ j ∈ range (m+m), (1+z^(j+1)) = 1 := by
    apply mul_left_cancel₀ (show ∏ j ∈ range (m+m), (1-z^(j+1)) ≠ 0 by
      rw [h.prod_one_sub_pow_eq_order,← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    rw [mul_one,← prod_mul_distrib,h.prod_one_sub_pow_eq_order,← sq]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_mul,mul_comm 2,pow_mul]
    ring
  rw [prod_range_add,← prod_range_reflect (fun j => 1+z^(m+j+1)) m] at e
  rw [prod_mul_distrib]
  refine Eq.trans ?_ e
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  congr 1
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add,show m+(m-1-j)+1+(j+1) = m+m+1 by omega,h.pow_eq_one]

theorem even_product (h : IsPrimitiveRoot z (m+1+m+1)) :
    ∏ j ∈ range m, ((1+z^(j+1)) * (1+(z^(j+1))⁻¹)) = m+1 := by
  have e := h.prod_one_sub_pow_eq_order
  have neg : z^(m+1) = -1 :=
    (h.pow (by omega) (by omega : m+1+m+1 = (m+1)*2)).eq_neg_one_of_two_right
  rw [prod_range_add,prod_range_succ,neg,← prod_range_reflect (fun j => 1-z^(j+1)) m] at e
  have l : (∏ j ∈ range m, (1-z^(m-1-j+1))) = ∏ j ∈ range m, (1+(z^(j+1))⁻¹) := by
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [sub_eq_add_neg]
    congr 1
    apply eq_inv_of_mul_eq_one_left
    rw [neg_mul,← pow_add,show m-1-j+1+(j+1) = m+1 by omega,neg,neg_neg]
  have r : (∏ j ∈ range m, (1-z^(m+1+j+1))) = ∏ j ∈ range m, (1+z^(j+1)) := by
    refine prod_congr rfl fun j _ => ?_
    rw [add_assoc (m+1),pow_add,neg,neg_one_mul,sub_neg_eq_add]
  rw [l,r] at e
  push_cast at e
  rw [prod_mul_distrib]
  linear_combination e / 2

end CatLib.WZW
