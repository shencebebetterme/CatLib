/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:25:02 +08:00
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # The reciprocal-square moment of a polynomial

The bottom three coefficients recover the power sum, with repetitions,
of the inverses of the roots. The formula is additive on products.
-/

@[expose] public section
namespace CatLib
open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

def reciprocalSquareMoment (p : K[X]) : K :=
  (p.coeff 1 / p.coeff 0)^2-2*p.coeff 2 / p.coeff 0

theorem reciprocalSquareMoment_mul (p q : K[X]) (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0) :
    reciprocalSquareMoment (p*q) = reciprocalSquareMoment p+reciprocalSquareMoment q := by
  have two : (p*q).coeff 2 = p.coeff 0*q.coeff 2+p.coeff 1*q.coeff 1+p.coeff 2*q.coeff 0 := by
    rw [coeff_mul,Finset.Nat.antidiagonal_eq_map]
    simp [Finset.sum_range_succ]
    rfl
  rw [reciprocalSquareMoment,Polynomial.mul_coeff_one,two,Polynomial.mul_coeff_zero]
  unfold reciprocalSquareMoment
  field_simp
  ring

theorem reciprocalSquareMoment_roots {ι : Type*} [Fintype ι] (r : ι → K) (nz : ∀ i, r i ≠ 0) :
    reciprocalSquareMoment (∏ i, (X-C (r i))) = ∑ i, (r i)⁻¹^2 := by
  classical
  have c0 (s : Finset ι) : (∏ i ∈ s, (X-C (r i))).coeff 0 ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi h =>
      rw [Finset.prod_insert hi,Polynomial.mul_coeff_zero]
      exact mul_ne_zero (by simp [nz]) h
  have factor (i) : reciprocalSquareMoment (X-C (r i)) = (r i)⁻¹^2 := by
    simp [reciprocalSquareMoment,Polynomial.coeff_X]
  have all (s : Finset ι) : reciprocalSquareMoment (∏ i ∈ s, (X-C (r i))) = ∑ i ∈ s, (r i)⁻¹^2 := by
    induction s using Finset.induction_on with
    | empty => simp [reciprocalSquareMoment,Polynomial.coeff_one]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,reciprocalSquareMoment_mul _ _ (by simp [nz]) (c0 s),factor,ih]
  exact all Finset.univ

/-- The logarithmic derivative at zero recovers the sum of reciprocal
roots, with the opposite sign. -/
theorem quotient_coeff_one_roots {ι : Type*} [Fintype ι] (r : ι → K) (nz : ∀ i, r i ≠ 0) :
    let p := ∏ i, (X-C (r i))
    p.coeff 0 ≠ 0 ∧ p.coeff 1 / p.coeff 0 = -∑ i, (r i)⁻¹ := by
  classical
  have aux (s : Finset ι) :
      let p := ∏ i ∈ s, (X-C (r i))
      p.coeff 0 ≠ 0 ∧ p.coeff 1 / p.coeff 0 = -∑ i ∈ s, (r i)⁻¹ := by
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | insert i s hi ih =>
      let p := ∏ j ∈ s, (X-C (r j))
      obtain ⟨pn,eq⟩ := ih
      change p.coeff 0 ≠ 0 at pn
      change p.coeff 1 / p.coeff 0 = _ at eq
      simp only [Finset.prod_insert hi,Finset.sum_insert hi,Polynomial.mul_coeff_one,
        Polynomial.mul_coeff_zero,coeff_sub,coeff_X,coeff_C,ite_true,one_ne_zero,
        ite_false,zero_sub,sub_zero]
      refine ⟨mul_ne_zero (neg_ne_zero.mpr (nz i)) pn,?_⟩
      change (-r i*p.coeff 1+1*p.coeff 0)/(-r i*p.coeff 0) = _
      rw [neg_add,← eq]
      field_simp [nz i,pn]
      ring
  exact aux Finset.univ

end CatLib
