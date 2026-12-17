/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:23:17 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicInducedUnit
public import CatLib.Classification.RankFour.QuarticTraceDomination
public import CatLib.Classification.RankFour.CubicActualNorm

/-! # Casimir traces and reciprocal masses in a cubic frame -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open Matrix Polynomial Classical

/-- Orthogonality and the fusion rules diagonalize the Casimir, including
the rational eigenline and all three cubic eigenlines. -/
theorem CubicFrame.casimirPolynomial {P : Parameters} {d : Fin 4→ℂ} (F : CubicFrame P d) (ch : P.IsCharacter d) :
    tensorCasimirPolynomial P.tensor=∏ j,(X-Polynomial.C (cubicCodegrees F.r F.τ d j)) := by
  let R := cubicCharacterMatrix F.r F.τ d
  let H := cubicCodegrees F.r F.τ d
  let A (i : Fin 4) := Matrix.of (fun j k => (P.tensor i j k:ℂ))
  have sy (i) : (A i)ᵀ=A i := by
    ext j k
    change (P.tensor i k j:ℂ)=P.tensor i j k
    congr 1
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  have gram : R*R.transpose=diagonal H := by
    ext i j
    change R i ⬝ᵥ R j=_
    by_cases h : i=j
    · subst j
      rw [diagonal_apply_eq];exact F.diag i
    · rw [diagonal_apply_ne _ h];exact F.orthogonal i j h
  have det : R.det≠0 := by
    have v := congrArg Matrix.det gram
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal] at v
    exact left_ne_zero_of_mul (v ▸ Finset.prod_ne_zero_iff.mpr fun j _ => F.nz j)
  have eig (i : Fin 4) : R*A i=diagonal (fun k => R k i)*R := by
    ext k j
    rw [Matrix.mul_apply,Matrix.diagonal_mul,((F.row_character ch k).2 i j)]
    apply Finset.sum_congr rfl
    intro l _
    change R k l*(A i) l j=(A i) j l*R k l
    have tr : (A i) l j=(A i) j l := congrFun (congrFun (sy i) j) l
    rw [tr,mul_comm]
  have f := CasimirSignBlocks.character_casimir_charpoly A R (fun k t => R t k)
    (R.isUnit_iff_isUnit_det.mpr det.isUnit) sy eig
  change tensorCasimirPolynomial P.tensor=_
  refine f.trans (Finset.prod_congr rfl fun i _ => ?_)
  congr 2
  simpa only [R,dotProduct,pow_two] using F.diag i

/-- For a positive cubic triple the reciprocal-square sum is determined
by the trace, norm, and complementary reciprocal. -/
theorem cubic_reciprocal_mass (v : Fin 3→ℝ) (pos : ∀ i,0<v i) (p : ℝ) (col : p+∑ i,(v i)⁻¹=1) :
    p^2+(∑ i,(v i)⁻¹^2) = 1-2*p+2*p^2 - 2*(∑ i,v i)/(∏ i,v i) := by
  have sum : (∑ i,(v i)⁻¹)=1-p := by linarith only [col]
  rw [Fin.sum_univ_three] at sum
  rw [Fin.sum_univ_three,Fin.sum_univ_three,Fin.prod_univ_three]
  calc
    _ = p^2+((v 0)⁻¹+(v 1)⁻¹+(v 2)⁻¹)^2-2*(v 0+v 1+v 2)/(v 0*v 1*v 2) := by
      field_simp [(pos 0).ne',(pos 1).ne',(pos 2).ne'];ring
    _ = _ := by rw [sum];ring

end CatLib.RankFour.Parameters
