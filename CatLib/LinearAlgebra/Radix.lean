/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:10:50 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Certifying a finite system of integer equations by radix evaluation

If the residuals have absolute value less than the radix, a single
integer equality verifies all of the equations. The exponents need only
be distinct, so tensor coordinates may be packed in any order.
-/

@[expose] public section
namespace CatLib.Radix
open Finset

theorem zero {ι : Type*} [Fintype ι] (e : ι → ℕ) (inj : Function.Injective e)
    {b : ℤ} (pos : 0 < b) {x : ι → ℤ} (bound : ∀ i, |x i| < b)
    (check : ∑ i, x i * b ^ e i = 0) (i : ι) : x i = 0 := by
  classical
  by_contra h
  obtain ⟨j,hj,least⟩ := exists_min_image (univ.filter fun k => x k ≠ 0) e
    ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hj' := (mem_filter.mp hj).2
  have div : b^(e j + 1) ∣ ∑ k ∈ univ.erase j, x k * b^e k := by
    apply dvd_sum
    intro k hk
    by_cases hk' : x k = 0
    · simp [hk']
    have lt := lt_of_le_of_ne (least k (mem_filter.mpr ⟨mem_univ _,hk'⟩))
      (fun a => (mem_erase.mp hk).1 (inj a.symm))
    exact dvd_mul_of_dvd_right (pow_dvd_pow b lt) _
  rw [sum_erase_eq_sub (mem_univ j),check,zero_sub,dvd_neg,pow_succ,mul_comm (x j)] at div
  have d : b ∣ x j := (mul_dvd_mul_iff_left (pow_ne_zero _ pos.ne')).mp div
  exact (bound j).not_ge (Int.le_of_dvd (abs_pos.mpr hj') ((dvd_abs _ _).mpr d))

theorem grid {n m l : ℕ} {b : ℤ} (pos : 0 < b) {x : Fin n → Fin m → Fin l → ℤ}
    (bound : ∀ i j k, |x i j k| < b)
    (check : ∑ i, ∑ j, ∑ k, x i j k * b ^ (i.val + n * (j.val + m * k.val)) = 0)
    (i : Fin n) (j : Fin m) (k : Fin l) : x i j k = 0 := by
  let e (p : Fin n × Fin m × Fin l) := p.1.val + n * (p.2.1.val + m * p.2.2.val)
  have pair {a : ℕ} {v w : Fin a} {s t : ℕ} (h : v.val + a*s = w.val + a*t) :
      v = w ∧ s = t := by
    have vw := congrArg (· % a) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.isLt,Nat.mod_eq_of_lt w.isLt] at vw
    have q := Fin.ext vw
    subst w
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (v.pos) (Nat.add_left_cancel h)⟩
  have inj : Function.Injective e := by
    rintro ⟨u,v,w⟩ ⟨u',v',w'⟩ h
    obtain ⟨rfl,a⟩ := pair (v := u) (w := u') (s := v.val + m*w.val) (t := v'.val + m*w'.val) h
    obtain ⟨rfl,c⟩ := pair a
    rw [Fin.ext c]
  refine zero e inj pos (x := fun p => x p.1 p.2.1 p.2.2)
    (fun p => bound _ _ _) ?_ (i,j,k)
  simpa only [Fintype.sum_prod_type,e] using check

end CatLib.Radix
