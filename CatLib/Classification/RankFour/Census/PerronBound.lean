/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/
module

public import CatLib.Classification.RankFour.Census.Perron
public import CatLib.Classification.RankFour.ThirdMomentBound
public import CatLib.FusionCategory.Dimension.CasimirSpectrum

/-! # The Perron third-moment obstruction

Positivity of a shift of the real Casimir bounds the trial point by
the Perron dimension. The third-moment inequality can then be checked
entirely in the integers, without enumerating the factors of a quartic.

The reciprocal moment formula and the shifted Casimir argument are
adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §§5–6 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.Census
open CategoryTheory CatLib.SelfDualSphericalization FusionCenter Polynomial

/-- The characteristic polynomial evaluated in the integers. -/
theorem Coefficients.evalInt_eq (q : Coefficients) (x : ℤ) :
    q.evalInt x = q.polynomial.eval x := by
  simp [evalInt,polynomial]
  ring

/-- For a genuine fusion table the characteristic polynomial is strictly
positive at every real shift above the global Perron dimension. -/
theorem eval_positive_above_perron {t : FusionTable 4} (ht : t.Laws 0 id)
    (P : Parameters) (hP : ∀ i j k, P.tensor i j k = (t i j k : ℤ))
    (L : ℤ) (hD : t.globalFPDim < L) : 0 < (coefficients P.casimir).evalInt L := by
  have cast (i j : Fin 4) : (P.casimir i j : ℝ) = t.realCasimir i j := by
    simp only [Parameters.casimir,FusionTable.realCasimir,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.transpose_apply,Matrix.of_apply,hP,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      FusionTable.characterMatrix]
  let φ := Int.castRingHom ℝ
  have matrix : φ.mapMatrix (Matrix.scalar (Fin 4) L - P.casimir) =
      Matrix.diagonal (fun _ : Fin 4 => (L : ℝ)) - t.realCasimir := by
    ext i j
    change (((if i = j then L else 0) - P.casimir i j : ℤ) : ℝ) = _
    rw [Int.cast_sub,cast,Matrix.sub_apply,Matrix.diagonal_apply]
    split <;> simp
  rw [Coefficients.evalInt_eq,coefficients_polynomial,Matrix.eval_charpoly]
  have pos := (ht.posDef_casimir_shift hD).det_pos
  rw [← matrix,← RingHom.map_det] at pos
  change (0:ℝ) < (((Matrix.scalar (Fin 4)) L - P.casimir).det : ℝ) at pos
  exact_mod_cast pos

namespace Coefficients

/-- The reciprocal-square power sum, evaluated over the rationals. -/
def rationalMoment (q : Coefficients) : ℚ :=
  ((q.linear : ℚ)/q.constant)^2-2*q.quadratic/q.constant

theorem rationalMoment_complex (P : Parameters) :
    ((coefficients P.casimir).rationalMoment : ℂ) =
      reciprocalSquareMoment (tensorCasimirPolynomial P.tensor) := by
  rw [tensorCasimirPolynomial_parameters,← coefficients_polynomial]
  generalize coefficients P.casimir = q
  have coeff {R : Type} [Ring R] (z : ℤ) (k : ℕ) (hk : k ≠ 0) :
      ((z : Polynomial R).coeff k) = 0 := by
    rw [← map_intCast (Polynomial.C : R →+* Polynomial R) z,Polynomial.coeff_C]
    simp [hk]
  simp [rationalMoment,reciprocalSquareMoment,Coefficients.polynomial,Polynomial.coeff_X_pow,
    Polynomial.coeff_X,coeff]

theorem rationalMoment_mul (q : Coefficients) (nz : 0 < q.constant ^ 2) :
    (q.rationalMoment : ℝ) * (q.constant ^ 2 : ℤ) =
      ((q.linear ^ 2 - 2*q.quadratic*q.constant : ℤ) : ℝ) := by
  have ne : (q.constant : ℝ) ≠ 0 := by
    exact_mod_cast (show q.constant ≠ 0 by intro z;rw [z] at nz;norm_num at nz)
  simp only [rationalMoment,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_intCast,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
  field_simp

end Coefficients

private theorem clear_gap {w L T : ℝ} {num den gap : ℤ}
    (denPos : 0 < den) (ratio : w * den = num)
    (gapEq : (gap : ℝ) = (36*(num : ℝ) - 10*den)*L - 16*den)
    (pos : 0 < gap) (large : T*L*(den:ℝ)^2 < (gap:ℝ)^2) :
    0 < (36*w-10)*L-16 ∧ T*L < ((36*w-10)*L-16)^2 := by
  have de : (0 : ℝ) < den := by exact_mod_cast denPos
  have eq : (gap:ℝ) = ((36*w-10)*L-16)*den := by rw [gapEq,← ratio];ring
  have gp : (0 : ℝ) < gap := by exact_mod_cast pos
  rw [eq] at gp
  rw [eq,mul_pow] at large
  exact ⟨pos_of_mul_pos_left gp de.le,lt_of_mul_lt_mul_right large (sq_nonneg _)⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Self-dual simples give a table with the identity involution in
any unit-first numbering. -/
theorem laws_of_selfDual {n : ℕ} [NeZero n] (sd : SelfDualSimples C)
    (e : Fin n ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ) :
    (categoryTable ℂ e).Laws 0 id := by
  have dual (i) : fusionDualClass ℂ (e i) = e i := by
    let := simple_rightDual ℂ (e i).rep
    exact ((SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr (sd (e i)))).symm
  simpa only [← hu,dual,Equiv.symm_apply_apply,Function.id_def] using categoryTable_laws ℂ e

/-- A category with a Perron conjugate passes the factor-free test. -/
theorem perronTest_of_global (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (hp : σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) =
      (fusionGlobalFPDim (C := C) ℂ : ℂ)) :
    perronTest (Parameters.read (ordinaryTensor e)) = true := by
  let P := Parameters.read (ordinaryTensor e)
  let q := coefficients P.casimir
  let L := q.trial
  let den := q.constant^2
  let num := q.linear^2 - 2*q.quadratic*q.constant
  let gap := (36*num - 10*den)*L - 16*den
  let w := (reciprocalSquareMoment (tensorCasimirPolynomial P.tensor)).re
  rw [perronTest,gramEntries_eq]
  simp only [Bool.not_eq_true']
  apply decide_eq_false
  change ¬(0 < L ∧ q.evalInt L ≤ 0 ∧ 0 < den ∧ 0 < gap ∧ P.thirdWeightNorm*L*den^2 < gap^2)
  rintro ⟨pos,sgn,nonzero,sign,large⟩
  have lower : (L : ℝ) ≤ fusionGlobalFPDim (C := C) ℂ := by
    by_contra! small
    exact (not_lt.mpr sgn) (eval_positive_above_perron (laws_of_selfDual sd e hu) P
      (fun i j k => by rw [show P.tensor = _ from read_ordinaryTensor sd e hu];rfl)
      L ((categoryTable_globalFPDim ℂ e).trans_lt small))
  have ratio : w * den = num := by
    have rw' : w = (q.rationalMoment : ℝ) := by
      simpa only [Complex.ratCast_re] using
        (congrArg Complex.re (Coefficients.rationalMoment_complex P)).symm
    rw [rw']
    exact q.rationalMoment_mul nonzero
  have eq : (gap : ℝ) = (36*(num : ℝ) - 10*den)*L - 16*den := by
    simp only [gap,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  obtain ⟨a,b⟩ := clear_gap (T := (P.thirdWeightNorm : ℝ)) nonzero ratio eq sign
    (by exact_mod_cast large)
  obtain ⟨H,small,square⟩ := spherical_third_moment_bound sd e hu p hs σ
  rw [hp,Complex.ofReal_re] at small square
  exact third_moment_contradiction (by exact_mod_cast pos) lower small square a b

end CatLib.RankFour.Census
