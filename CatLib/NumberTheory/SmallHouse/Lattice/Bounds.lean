/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:49:32 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Gram

/-! # The dual trace lattice bounds all 24 coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Lattice
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate

def dual (s : Bool) (i j : Index) : ℤ :=
  let a := residue i
  let b := residue j
  let f := fun (k : ℕ) => (if 3 ∣ k then 2 else 1 : ℤ) *
    (if 5 ∣ k then 2 else 1 : ℤ) * (if 7 ∣ k then 2 else 1 : ℤ)
  f (a + (210 - b)) + sign s * f (a+b)

theorem symmetric : ∀ (s : Bool) (i j : Index), gram s i j = gram s j i := by decide +kernel

theorem inverse : ∀ (s : Bool) (i j : Index), ∑ k, dual s i k * gram s k j =
    if i = j then 105 else 0 := by decide +kernel

theorem diagonal : ∀ (s : Bool) (i : Index), dual s i i ≤ 9 := by decide +kernel

theorem qform_nonneg (s : Bool) (a : Index → ℤ) : 0 ≤ qform (gram s) a := by
  obtain ⟨A⟩ := sample (by decide : 0 < 420)
  have mem : value s a ∈ R 420 := sum_mem fun i _ => mul_mem (by simp)
    (add_mem (pow_mem (root_mem prim.pow_eq_one) _) (conj_mem (pow_mem (root_mem prim.pow_eq_one) _)))
  have real : conj (value s a) = value s a := by
    simp only [value,map_sum,map_mul,map_intCast,tracePair,map_add,starRingEnd_self_apply]
    exact sum_congr rfl fun i _ => by rw [add_comm]
  have av : (A.mass (value s a) : ℂ) = avg A (value s a * value s a) := by
    nth_rw 3 [← real]
    simp only [Sample.mass,avg,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
      norm_sq_cast A.pos mem]
  have t := gram_eval A s a
  rw [← av] at t
  have cast : 24 * A.mass (value s a) = (qform (gram s) a:ℝ) := by exact_mod_cast t
  exact_mod_cast (by linarith [A.mass_nonneg (value s a)] : (0:ℝ) ≤ qform (gram s) a)

theorem cross (s : Bool) (a : Index → ℤ) (i : Index) :
    ∑ j, ∑ k, dual s i j * a k * gram s j k = 105 * a i := by
  rw [sum_comm]
  simp_rw [mul_right_comm (dual s i _) (a _) _,← sum_mul,inverse,ite_mul,zero_mul]
  simp

theorem upper (s : Bool) (a : Index → ℤ) (i : Index) (lt : qform (gram s) a < 92) : a i ≤ 2 := by
  have n := qform_nonneg s (fun j => 3*a j - dual s i j)
  have cr : ∑ j, ∑ k, a j * dual s i k * gram s j k = 105 * a i := by
    rw [sum_comm]
    simpa only [mul_comm (a _) (dual s _ _),symmetric s] using cross s a i
  have eq (j k) :
      (3*a j - dual s i j)*(3*a k - dual s i k)*gram s j k =
        9*(a j*a k*gram s j k) + dual s i j*dual s i k*gram s j k -
        3*(a j*dual s i k*gram s j k) - 3*(dual s i j*a k*gram s j k) := by ring
  simp only [qform,eq,sum_sub_distrib,sum_add_distrib,← mul_sum,cr,cross] at n
  unfold qform at lt
  linarith [diagonal s i]

theorem box (s : Bool) (a : Index → ℤ) (lt : qform (gram s) a < 92) (i : Index) :
    -2 ≤ a i ∧ a i ≤ 2 := by
  have lo := upper s (fun j => -(a j)) i (by simpa [qform] using lt)
  exact ⟨by omega,upper s a i lt⟩

end CatLib.CyclotomicMean.Lattice
