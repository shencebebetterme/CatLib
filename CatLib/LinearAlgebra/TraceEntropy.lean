/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:26:26 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenEquality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Tracial entropy of the squared modulus

The singular expansion gives the finite spectral sum for
`-t (x* x log (x* x))`, omitting zero eigenvalues. The Rényi
entropy uses reciprocal exponents `a = 1/p` and order `p/2`.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open Finset Real
open scoped Classical
attribute [local irreducible] schatten
set_option maxHeartbeats 500000
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]

def entropy (x : A) : ℝ :=
  let D := ht.expansion x;
  -∑ i, D.frame.mass t i * D.value i ^ 2 * log (D.value i ^ 2)

theorem entropy_zero : ht.entropy 0 = 0 := by
  have empty (i : (ht.expansion 0).Index) := ((ht.expansion 0).pos i).not_ge
    ((ht.singular_le _ i).trans_eq (ht.schatten_zero (by simp)))
  rw [entropy,sum_eq_zero (fun i _ => (empty i).elim),neg_zero]

theorem entropy_constant {x : A} {r : ℝ} (h : ∀ i, (ht.expansion x).value i = r) :
    ht.entropy x = -(ht.schatten (1/2) x ^ 2) * log (r^2) := by
  simp only [entropy,ht.schatten_two_sum,h,neg_mul,sum_mul]

theorem entropy_partial {x : A} (h : ∃ (c : ℂ) (v : A), v * star v * v = v ∧ x = c • v) :
    ht.entropy x = -(ht.schatten (1/2) x ^ 2) * log (ht.schatten 0 x ^ 2) :=
  ht.entropy_constant ((ht.two_eq_iff_constant x).mp ((ht.schatten_partial_iff x).mpr h))

theorem entropy_le_log_size {x : A} (h : ht.schatten (1/2) x = 1) :
    ht.entropy x ≤ log (ht.size x) := by
  have n : x ≠ 0 := fun k => zero_ne_one
    ((ht.schatten_zero (a := 1/2) (by norm_num)).symm.trans (k ▸ h))
  have p := ht.size_pos n
  let D := ht.expansion x
  let m := D.frame.mass t
  have q : ∑ i, m i * D.value i ^ 2 = 1 := by rw [← ht.schatten_two_sum,h,one_pow]
  have w : ∑ i, m i = ht.size x := (ht.size_eq x).symm
  have a (i : D.Index) :
      -(m i * D.value i ^ 2 * log (D.value i ^ 2)) - m i * D.value i ^ 2 * log (ht.size x)
        ≤ m i / ht.size x - m i * D.value i ^ 2 := by
    have k := sq_pos_of_pos (D.pos i)
    have r := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (inv_pos.mpr (mul_pos k p)))
      (mul_pos (D.frame.mass_pos ht i) k).le
    rw [log_inv,log_mul k.ne' p.ne'] at r
    change m i * D.value i ^ 2 * _ ≤ _ at r
    convert r using 1
    · ring
    · have z := D.pos i
      dsimp only [m]
      field_simp
  have b := sum_le_sum (s := univ) (fun i _ => a i)
  rw [sum_sub_distrib,sum_neg_distrib,← sum_mul,sum_sub_distrib,← sum_div,w,q,
    div_self p.ne',sub_self,one_mul] at b
  exact sub_nonpos.mp b

/-- Rényi entropy of `|x|²` at order `1/(2a)`, with the order
infinity value at `a = 0` and Shannon value at `a = 1/2`. -/
def renyi (a : ℝ) (x : A) : ℝ :=
  if a = 1/2 then ht.entropy x else log (ht.schatten a x) / (a-1/2)

theorem renyi_spectrum {a : ℝ} (ha : 0 < a) (e : a ≠ 1/2) {x : A} (n : x ≠ 0) :
    ht.renyi a x =
      log (∑ i, (ht.expansion x).frame.mass t i * (ht.expansion x).value i ^ a⁻¹) /
        (1 - 1/(2*a)) := by
  let D := ht.expansion x
  have p := ht.schatten_pos a n
  rw [renyi,ite_eq_right e]
  unfold schatten at p ⊢
  simp only [WeightedLp.lp,ite_eq_right ha.ne',SingularExpansion.norm_coeff] at p ⊢
  have k : 0 < ∑ i, D.frame.mass t i * D.value i ^ a⁻¹ := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_nonneg (D.frame.mass_pos ht i).le
      (Real.rpow_nonneg (D.pos i).le _)) ?_
    intro h
    change 0 < (∑ i, D.frame.mass t i * D.value i ^ a⁻¹) ^ a at p
    rw [← h,Real.zero_rpow ha.ne'] at p
    exact lt_irrefl _ p
  rw [Real.log_rpow k]
  have c : 1 - 1/(2*a) = (a-1/2)/a := by field_simp
  rw [c,div_div_eq_mul_div]
  ring

theorem renyi_weighted (a : ℝ) {x : A} (h : ht.schatten (1/2) x = 1) :
    (a-1/2) * ht.renyi a x = log (ht.schatten a x) := by
  rw [renyi]
  split
  · rename_i e
    rw [e,sub_self,zero_mul,h,log_one]
  · rename_i e
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr e)]

end CatLib.IsPositiveTrace
