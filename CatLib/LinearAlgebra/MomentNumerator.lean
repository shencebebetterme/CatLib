/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:15:12 +08:00
-/
module

public import CatLib.LinearAlgebra.PowerMoments
public import Mathlib.Algebra.Polynomial.Derivative

/-! # The partial-fraction numerator of a finite weighted spectrum -/

@[expose] public section
namespace CatLib
open Polynomial
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Numerator of the partial fractions with residues wᵢ and poles xᵢ,
over the common denominator ∏ (X − xᵢ). -/
noncomputable def momentNumerator (x w : I → R) : R[X] :=
  ∑ i, C (w i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))

private theorem telescope_coeff (Q : R[X]) (a : R) (n k : ℕ) :
    ∑ j ∈ Finset.range k, ((X - C a)*Q).coeff (n+j+1) * a^j =
      Q.coeff n - Q.coeff (n+k)*a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,pow_succ]
    rw [Nat.add_succ]
    ring_nf
    rw [show (n+k).succ = 1+n+k by omega]

/-- The coefficient of the partial-fraction numerator is a finite sum of
denominator coefficients times power moments. In degree four this gives the
coefficients of W in equation (3.10). -/
theorem coeff_momentNumerator [Nontrivial R] (x w : I → R) (n : ℕ) :
    let P : R[X] := ∏ i, (X - C (x i))
    (momentNumerator x w).coeff n =
      ∑ k ∈ Finset.range (Fintype.card I), P.coeff (n+k+1) * powerMoment x w k := by
  intro P
  let Q (i : I) : R[X] := ∏ j ∈ Finset.univ.erase i, (X - C (x j))
  have split (i) : (X - C (x i))*Q i = P :=
    Finset.mul_prod_erase Finset.univ (fun j => X - C (x j)) (Finset.mem_univ i)
  have cf (i) := telescope_coeff (Q i) (x i) n (Fintype.card I)
  have tail (i) : (Q i).coeff (n+Fintype.card I) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [show (Q i).natDegree = _ from natDegree_finsetProd_X_sub_C_eq_card _ _]
    have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    simp [Finset.card_erase_of_mem,Finset.mem_univ]
    omega
  simp only [split,tail,zero_mul,sub_zero] at cf
  simp only [momentNumerator,finsetSum_coeff,coeff_C_mul,powerMoment,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change w i * (Q i).coeff n = _
  rw [←cf i,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- At each support point the numerator is its weight times the derivative
of the denominator. The identity also holds when nodes coincide. -/
theorem eval_momentNumerator (x w : I → R) (i : I) :
    let P : R[X] := ∏ j, (X - C (x j))
    (momentNumerator x w).eval (x i) = w i * P.derivative.eval (x i) := by
  intro P
  let Q (j : I) : R[X] := ∏ k ∈ Finset.univ.erase j, (X - C (x k))
  have deriv : P.derivative.eval (x i) = (Q i).eval (x i) := by
    rw [show P = (X - C (x i)) * Q i from (Finset.mul_prod_erase Finset.univ (fun j => X - C (x j)) (Finset.mem_univ i)).symm]
    simp [derivative_mul]
  rw [deriv]
  simp only [momentNumerator,eval_finsetSum,eval_mul,eval_C]
  apply Finset.sum_eq_single i
  · intro j _ ne
    have hz : (Q j).eval (x i) = 0 := by
      rw [show Q j = _ from rfl,eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩)
      simp
    exact mul_eq_zero_of_right _ hz
  · simp

/-- Distinct nodes have nonzero derivative in the denominator. The quotient
of the numerator by that derivative recovers the weight at each node. -/
theorem powerMoment_weight_eq_div_derivative {K : Type*} [Field K] (x w : I → K)
    (distinct : Function.Injective x) (i : I) :
    let P : K[X] := ∏ j, (X - C (x j))
    w i = (momentNumerator x w).eval (x i) / P.derivative.eval (x i) := by
  intro P
  have nz : P.derivative.eval (x i) ≠ 0 := by
    rw [show P = (X - C (x i)) * ∏ j ∈ Finset.univ.erase i, (X-C (x j)) from
      (Finset.mul_prod_erase Finset.univ (fun j => X-C (x j)) (Finset.mem_univ i)).symm]
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (distinct h).symm)
  exact (eq_div_iff nz).mpr (eval_momentNumerator x w i).symm

end CatLib
