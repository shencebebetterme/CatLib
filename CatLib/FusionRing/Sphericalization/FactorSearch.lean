/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:31:50 +08:00
-/
module

public import CatLib.FusionRing.Sphericalization.TensorSearch
public import CatLib.NumberTheory.OstrikDNumber

/-! # Exact coefficient filters on finite signed-tensor candidates

A monic polynomial is encoded by its lower coefficients in ascending
order. This permits executable coefficient tests at every degree, while a
factorization certificate specifies which monic divisors the input list
contains.
-/

@[expose] public section
namespace CatLib.SignedTensorSearch
open Polynomial

/-- Lower coefficients of a monic polynomial in ascending degree order. -/
structure MonicData where
  lower : List ℤ
  deriving DecidableEq, Repr

namespace MonicData

/-- Horner evaluation in the polynomial ring. The empty list encodes 1. -/
noncomputable def horner : List ℤ → ℤ[X]
  | [] => 1
  | a::xs => C a+X*horner xs

noncomputable def polynomial (p : MonicData) : ℤ[X] := horner p.lower

def degree (p : MonicData) : ℕ := p.lower.length

def coefficient : List ℤ → ℕ → ℤ
  | [], 0 => 1
  | [], _+1 => 0
  | a::_, 0 => a
  | _::xs, i+1 => coefficient xs i

def coeff (p : MonicData) : ℕ → ℤ := coefficient p.lower

@[simp] theorem coeff_polynomial (p : MonicData) (i : ℕ) : p.polynomial.coeff i=p.coeff i := by
  obtain ⟨xs⟩ := p
  change (horner xs).coeff i=coefficient xs i
  induction xs generalizing i with
  | nil => cases i <;> simp [horner,coefficient,Polynomial.coeff_one]
  | cons a xs ih => cases i <;> simp only [horner,coefficient,coeff_add,Polynomial.coeff_C] <;> simp [ih]

private theorem coefficient_top (xs : List ℤ) : coefficient xs xs.length=1 := by
  induction xs with | nil => rfl | cons a xs ih => exact ih

private theorem coefficient_above (xs : List ℤ) (i : ℕ) (h : xs.length < i) : coefficient xs i=0 := by
  induction xs generalizing i with
  | nil => cases i with | zero => simp at h | succ => rfl
  | cons a xs ih => cases i with
    | zero => simp at h
    | succ i => exact ih i (by simpa using h)

@[simp] theorem natDegree_polynomial (p : MonicData) : p.polynomial.natDegree=p.degree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    exact (coeff_polynomial ..).trans (coefficient_above _ _ hi)
  · rw [coeff_polynomial]
    exact (coefficient_top _).trans_ne one_ne_zero

theorem monic (p : MonicData) : p.polynomial.Monic := by
  change p.polynomial.coeff p.polynomial.natDegree=1
  rw [natDegree_polynomial,coeff_polynomial]
  exact coefficient_top _

/-- Exact test of every coefficient divisibility from 1 to the degree. -/
def dNumber (p : MonicData) : Bool :=
  (List.range p.degree).all fun j =>
    decide (p.coeff 0^(j+1) ∣ p.coeff (p.degree-(j+1))^p.degree)

theorem dNumber_iff (p : MonicData) : p.dNumber=true ↔ OstrikCoefficientCriterion p.polynomial := by
  simp only [dNumber,List.all_eq_true,List.mem_range,decide_eq_true_eq,OstrikCoefficientCriterion,
    natDegree_polynomial,coeff_polynomial]
  constructor
  · rintro h (_|i) hi le
    · omega
    · exact h i (by omega)
  · intro h i hi
    exact h (i+1) (by omega) (by omega)

end MonicData

/-- A complete finite list of the positive-degree monic integer divisors.
The list may contain repeated entries. -/
def FactorCertificate (q : ℤ[X]) (factors : List MonicData) : Prop :=
  ∀ p : ℤ[X], (∃ row ∈ factors, row.polynomial=p) ↔ p.Monic ∧ 0<p.natDegree ∧ p ∣ q

/-- Retain exactly the positive-degree factors accepted by Ostrik's test. -/
def eligibleFactors (factors : List MonicData) : List MonicData :=
  factors.filter fun row => decide (0<row.degree) && row.dNumber

theorem eligibleFactors_iff {q : ℤ[X]} {factors : List MonicData}
    (cert : FactorCertificate q factors) (p : ℤ[X]) :
    (∃ row ∈ eligibleFactors factors, row.polynomial=p) ↔
      p.Monic ∧ 0<p.natDegree ∧ p∣q ∧ OstrikCoefficientCriterion p := by
  constructor
  · rintro ⟨row,mem,rfl⟩
    obtain ⟨present,checks⟩ := List.mem_filter.mp mem
    obtain ⟨m,d,div⟩ := (cert _).mp ⟨row,present,rfl⟩
    simp only [Bool.and_eq_true] at checks
    exact ⟨m,d,div,row.dNumber_iff.mp checks.2⟩
  · rintro ⟨m,d,div,crit⟩
    obtain ⟨row,present,rfl⟩ := (cert _).mpr ⟨m,d,div⟩
    refine ⟨row,List.mem_filter.mpr ⟨present,?_⟩,rfl⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by simpa using d,row.dNumber_iff.mpr crit⟩

/-- The candidate tensor must have a permitted nonconstant d-number factor.
The additional executable condition can test its degree, norm or trace. -/
def spectralTest {n : ℕ} (factors : Tensor n → List MonicData)
    (accept : Tensor n → MonicData → Bool) (T : Tensor n) : Bool :=
  (eligibleFactors (factors T)).any (accept T)

theorem spectralTest_iff {n : ℕ} (factors : Tensor n → List MonicData)
    (accept : Tensor n → MonicData → Bool) (T : Tensor n) :
    spectralTest factors accept T = true ↔ ∃ row ∈ factors T, 0<row.degree ∧
      OstrikCoefficientCriterion row.polynomial ∧ accept T row=true := by
  simp only [spectralTest,List.any_eq_true,eligibleFactors,List.mem_filter,Bool.and_eq_true,
    decide_eq_true_eq,MonicData.dNumber_iff]
  grind

end CatLib.SignedTensorSearch
