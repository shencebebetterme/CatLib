/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:38:08 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Interpolation for reciprocal pairs of vector eigenvalues

Each reciprocal pair contributes a palindromic quadratic factor.
Deleting one distinct factor per label gives a family of polynomials
whose coefficient functions interpolate on any subset of the labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.VectorKernel
open Polynomial Finset
open scoped Classical

def quadratic (x : ℂ) : ℂ[X] := (1 + X*C x) * (1 + X*C x⁻¹)

theorem quadratic_eq {x : ℂ} (hx : x ≠ 0) :
    quadratic x = 1 + X * C (x+x⁻¹) + X^2 := by
  have he : C x * C x⁻¹ = (1 : ℂ[X]) := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  rw [quadratic,map_add]
  linear_combination X^2 * he

private theorem quadratic_reflect {x : ℂ} (hx : x ≠ 0) :
    (quadratic x).natDegree ≤ 2 ∧ (quadratic x).reflect 2 = quadratic x := by
  rw [quadratic_eq hx]
  constructor
  · apply (natDegree_add_le ..).trans
    refine max_le ((natDegree_add_le ..).trans ?_) ?_
    · exact max_le (by simp) ((natDegree_mul_le).trans (by simp))
    · simp
  · have e : (X : ℂ[X]).reflect 2 = X := by
      simpa [revAt_le (show 1 ≤ 2 by decide)] using reflect_monomial 2 1 (R := ℂ)
    rw [mul_comm X, reflect_add, reflect_add, reflect_one, reflect_C_mul, e,
      reflect_monomial, revAt_le le_rfl, tsub_self, pow_zero]
    ring

theorem prod_reflect {ι : Type*} (f : ι → ℂ) (hf : ∀ i, f i ≠ 0) (s : Finset ι) :
    let p := ∏ i ∈ s, quadratic (f i)
    p.natDegree ≤ 2*s.card ∧ p.reflect (2*s.card) = p := by
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | @insert i s hi ih =>
    obtain ⟨h,e⟩ := quadratic_reflect (hf i)
    obtain ⟨hs,es⟩ := ih
    dsimp only
    rw [prod_insert hi, card_insert_of_notMem hi, mul_add, mul_one, add_comm (2*s.card)]
    exact ⟨natDegree_mul_le.trans (add_le_add h hs),by rw [reflect_mul _ _ h hs,e,es]⟩

theorem independent_of_recurrence {ι : Type} (x : ι → ℂ) (hx : Function.Injective x)
    (e : ι → ℕ → ℂ) (Q : ℕ → ℂ) (unit : ∀ i, e i 0 = 1)
    (recurrence : ∀ i m, e i (m+1) + e i m * x i + (if m = 0 then 0 else e i (m-1)) = Q m)
    (r : ℕ) (R : Finset ι) (hr : R.card ≤ r) (f : ι → ℂ)
    (h : ∀ m < r, ∑ j ∈ R, f j * e j m = 0) : ∀ j ∈ R, f j = 0 := by
  induction R using Finset.induction_on generalizing r f with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hr
    have hz : ∑ j ∈ insert i s, f j = 0 := by simpa [unit] using h 0 (by omega)
    let g := fun j => f j * (x j - x i)
    have hg (m : ℕ) (hm : m < r-1) : ∑ j ∈ s, g j * e j m = 0 := by
      have hprev : ∑ j ∈ insert i s, f j * (if m = 0 then 0 else e j (m-1)) = 0 := by
        by_cases he : m = 0
        · simp [he]
        simp only [ite_eq_right he]
        exact h _ (by omega)
      have he (j) : g j * e j m = f j * Q m - f j * e j (m+1) -
          f j * (if m = 0 then 0 else e j (m-1)) - f j * e j m * x i := by
        rw [← recurrence j m]
        unfold g
        ring
      suffices ∑ j ∈ insert i s, g j * e j m = 0 by
        rw [sum_insert hi] at this
        simpa [g] using this
      simp only [he, sum_sub_distrib, ← sum_mul, hz, h (m+1) (by omega), hprev, h m (by omega),
        zero_mul, sub_zero]
    have hzero (j) (hj : j ∈ s) : f j = 0 := by
      have ne : j ≠ i := by rintro rfl; contradiction
      exact (mul_eq_zero.mp (ih (r-1) (by omega) g hg j hj)).resolve_right (sub_ne_zero.mpr (hx.ne ne))
    rw [sum_insert hi, sum_eq_zero hzero, add_zero] at hz
    intro j hj
    rcases mem_insert.mp hj with rfl|hs
    · exact hz
    exact hzero _ hs

end CatLib.WZW.VectorKernel
