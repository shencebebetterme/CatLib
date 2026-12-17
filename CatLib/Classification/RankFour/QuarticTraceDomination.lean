/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:55:05 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticProbability
public import CatLib.Classification.RankFour.CasimirObstruction
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Trace domination of the ordinary and signed quartic spectra -/

@[expose] public section
namespace CatLib.RankFour
open CategoryTheory Polynomial Matrix CasimirSignBlocks SelfDualSphericalization

/-- This identity counts roots with multiplicity. -/
theorem casimirTrace_eq_sum_roots (t : SignedTensor) (f : Fin 4 → ℂ)
    (root : tensorCasimirPolynomial t=∏ i,(X-Polynomial.C (f i))) :
    (casimirTrace t:ℂ)=∑ i,f i := by
  let A := casimir (fun k => Matrix.of (fun i j => (t k i j:ℂ)))
  have tr : A.trace = (tensorCasimirPolynomial t).roots.sum := A.trace_eq_sum_roots_charpoly
  rw [root,roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (f i)))] at tr
  simp only [roots_X_sub_C,Multiset.bind_singleton] at tr
  apply Eq.trans _ tr
  rw [casimirTrace_eq_sum,show A=∑ k, (Matrix.of (fun i j => (t k i j:ℂ)))*(Matrix.of (fun i j => (t k i j:ℂ)))ᵀ from rfl,Matrix.trace_sum]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.of_apply,Int.cast_sum,pow_two,Int.cast_mul]

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The sum of all signed codegrees is bounded by the sum of all ordinary
codegrees, by the pointwise bound on channel multiplicities. -/
theorem signed_trace_le_ordinary (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (f g : Fin 4 → ℂ) (fr : tensorCasimirPolynomial (ordinaryTensor e)=∏ i,(X-Polynomial.C (f i)))
    (gr : tensorCasimirPolynomial (signedTensor sd e)=∏ i,(X-Polynomial.C (g i))) :
    (∑ i,g i).re ≤ (∑ i,f i).re := by
  rw [← casimirTrace_eq_sum_roots _ g gr,← casimirTrace_eq_sum_roots _ f fr]
  simp only [Complex.intCast_re]
  apply Int.cast_le.mpr
  rw [casimirTrace_eq_sum,casimirTrace_eq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  have bound := (signedTensor_entry sd e i j k).1
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans bound)).mpr bound

end CatLib.RankFour
