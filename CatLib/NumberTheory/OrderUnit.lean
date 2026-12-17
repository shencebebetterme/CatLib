/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:15:30 +08:00
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Algebraic units in orders

An algebraic unit belonging to an order has its inverse in that order.
The argument applies to any subring of a field.
-/

@[expose] public section
namespace CatLib
open Polynomial

theorem inv_mem_of_integral_inv {K : Type*} [Field K] (S : Subring K) {x : K}
    (hx : x ∈ S) (hi : IsIntegral ℤ x⁻¹) : x⁻¹ ∈ S := by
  by_cases nz : x=0
  · simp [nz]
  let : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero nz)
  obtain ⟨p,mon,root⟩ := hi
  have rev : aeval x p.reverse=0 := by
    simpa only [invOf_eq_inv,inv_inv,← aeval_def] using
      (eval₂_reverse_eq_zero_iff (algebraMap ℤ K) x⁻¹ p).mpr root
  have eval_mem (q : ℤ[X]) : aeval x q ∈ S := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simpa only [map_add] using S.add_mem hf hg
    | monomial n a => simpa [aeval_monomial] using S.mul_mem (intCast_mem S a) (S.pow_mem hx n)
  have cut := congrArg (aeval x) p.reverse.divX_mul_X_add
  simp only [map_add,map_mul,aeval_X,coeff_zero_reverse,mon.leadingCoeff,map_one,rev] at cut
  have eq : -aeval x p.reverse.divX=x⁻¹ := by
    apply (mul_left_inj' nz).mp
    rw [neg_mul,inv_mul_cancel₀ nz]
    linear_combination -cut
  exact eq ▸ S.neg_mem (eval_mem _)

end CatLib
