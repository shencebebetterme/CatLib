/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:36:18 +08:00
-/
module

public import CatLib.FusionRing.Dimension.CasimirCharacterSpectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Normalization of the reciprocal Casimir eigenvalues

Multiplying by each basis element carries the unit basis vector to that
basis element. Summing the corresponding diagonal coefficients of the
inverse Casimir therefore gives one.
-/

@[expose] public section
namespace CatLib.CasimirSignBlocks
open Matrix Polynomial
open scoped Matrix Polynomial Classical Ring
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

theorem inverse_casimir_trace (A : ι → Matrix ι ι K) (u : ι)
    (row : ∀ i j, A i u j = if i = j then 1 else 0)
    (sym : ∀ i, (A i)ᵀ = A i) (comm : ∀ i j, Commute (A i) (A j))
    (nz : IsUnit (casimir A)) : (casimir A)⁻¹.trace = 1 := by
  let B := casimir A
  have commuteB (i) : Commute (A i) B := by
    change A i*(∑ j, A j*(A j)ᵀ) = (∑ j, A j*(A j)ᵀ)*A i
    simp only [sym,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => ((comm i j).mul_right (comm i j)).eq
  have inv (i) : Commute (A i) B⁻¹ := by
    obtain ⟨V,hV⟩ := nz
    have com : Commute (A i) (V : Matrix ι ι K) := hV ▸ commuteB i
    rw [show B = (V : Matrix ι ι K) from hV.symm,← Matrix.coe_units_inv]
    exact com.units_inv_right
  have col (i j) : A i j u = if i=j then 1 else 0 := by
    have symm : A i j u = A i u j := congrArg (fun M : Matrix ι ι K => M u j) (sym i)
    exact symm.trans (row i j)
  have diag (i) : (A i*B⁻¹*A i) u u = B⁻¹ i i := by
    simp [Matrix.mul_apply,col,row]
  have h : 1 = (∑ i, A i*B⁻¹*A i) u u := by
    have eq : B*B⁻¹ = ∑ i, A i*B⁻¹*A i := by
      change (∑ i, A i*(A i)ᵀ)*B⁻¹ = _
      simp only [sym,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc ..).trans
        ((congrArg (A i * ·) (inv i).eq).trans (mul_assoc ..).symm)
    rw [← eq,Matrix.mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp nz),Matrix.one_apply_eq]
  simp only [Matrix.sum_apply,diag] at h
  exact h.symm

/-- The linear coefficient of the Casimir polynomial is minus the
constant coefficient. This is the coefficient form of Σ 1/fᵢ=1. -/
theorem casimir_coeff_one (A : ι → Matrix ι ι K) (u : ι)
    (row : ∀ i j, A i u j = if i = j then 1 else 0)
    (sym : ∀ i, (A i)ᵀ = A i) (comm : ∀ i j, Commute (A i) (A j))
    (h0 : (casimir A).charpoly.coeff 0 ≠ 0) :
    (casimir A).charpoly.coeff 1 = -(casimir A).charpoly.coeff 0 := by
  let B := casimir A
  have det : B.det ≠ 0 := by
    rw [B.det_eq_sign_charpoly_coeff]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h0
  have unit : IsUnit B := B.isUnit_iff_isUnit_det.mpr det.isUnit
  have tr := inverse_casimir_trace A u row sym comm unit
  have char := Matrix.charpoly_inv B⁻¹ (Matrix.isUnit_nonsing_inv_iff.mpr unit)
  rw [B.nonsing_inv_nonsing_inv det.isUnit] at char
  let c := (-1:K)^Fintype.card ι*B⁻¹.det⁻¹ʳ
  have factor : B.charpoly = C c * B⁻¹.charpolyRev := by
    simpa [c] using char
  have one : B⁻¹.charpolyRev.coeff 1 = -1 := (Matrix.coeff_charpolyRev_eq_neg_trace _).trans (congrArg Neg.neg tr)
  have zero : B⁻¹.charpolyRev.coeff 0 = 1 := by simp [Polynomial.coeff_zero_eq_eval_zero]
  change B.charpoly.coeff 1 = -B.charpoly.coeff 0
  simp [factor,Polynomial.coeff_C_mul,one,zero]

end CatLib.CasimirSignBlocks
