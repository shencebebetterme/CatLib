/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:57:31 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicIntegerNorm
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Torsion in the Gaussian field -/

@[expose] public section
namespace CatLib
open Complex IntermediateField
open scoped IntermediateField

private theorem gaussian_integer {x : ℂ} (h : x ∈ Algebra.adjoin ℤ ({I} : Set ℂ)) :
    ∃ a b : ℤ, x = a + b * I := by
  induction h using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨0,1,by simp⟩
  | algebraMap i => exact ⟨i,0,by simp⟩
  | add _ _ _ _ u v =>
    obtain ⟨a,b,rfl⟩ := u
    obtain ⟨c,d,rfl⟩ := v
    exact ⟨a+c,b+d,by push_cast; ring⟩
  | mul _ _ _ _ u v =>
    obtain ⟨a,b,rfl⟩ := u
    obtain ⟨c,d,rfl⟩ := v
    refine ⟨a*c-b*d,a*d+b*c,?_⟩
    push_cast
    linear_combination (b : ℂ) * d * I_sq

theorem pow_four_of_mem_gaussian {x : ℂ} (hx : IsOfFinOrder x) (mem : x ∈ ℚ⟮I⟯) :
    x ^ 4 = 1 := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have int : IsIntegral ℤ x := ⟨Polynomial.X^n-Polynomial.C 1,
    Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [e]⟩
  obtain ⟨a,b,rfl⟩ := gaussian_integer
    ((mem_cyclotomicRing_iff_isIntegral isPrimitiveRoot_I mem).mpr int)
  have eq := norm_eq_one_of_pow_eq_one e hn.ne'
  have norm := Complex.sq_norm ((a : ℂ) + b * I)
  rw [eq, one_pow, normSq_apply] at norm
  simp only [add_re, intCast_re, mul_re, intCast_im, I_re, I_im, mul_zero,
    sub_zero, add_zero, add_im, mul_im, mul_one, zero_add] at norm
  have sum : (1 : ℤ) = a*a + b*b := by exact_mod_cast norm
  have small : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 := by
    constructor
    · nlinarith [sq_nonneg b]
    refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b]
  obtain ⟨al,ar,bl,br⟩ := small
  interval_cases a <;> interval_cases b <;> norm_num at sum <;> norm_num
  · exact isPrimitiveRoot_neg_I.pow_eq_one

end CatLib
