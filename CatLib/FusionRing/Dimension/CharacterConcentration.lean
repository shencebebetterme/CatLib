/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:43:30 +08:00
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Character concentration and integral determinants

In a fusion character table the weights are reciprocal formal codegrees.
After the Perron eigenvalue is removed, character orthogonality supplies
the remaining mass. Arithmetic–geometric mean bounds the determinant of
the integral multiplication matrix at any rank.
-/

@[expose] public section
namespace CatLib
open scoped BigOperators
variable {I : Type*} [Fintype I] [Nonempty I]

/-- An integral determinant vanishes if the residual weighted spectral
mass puts its squared absolute value below one. The other eigenvalues may
be complex. With weights 1/f, the comparison on the right is the product
of the reciprocal codegrees. -/
theorem det_eq_zero_of_character_concentration {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℤ) (d : ℂ) (χ : I → ℂ) (w : I → ℝ) (positive : ∀ i, 0 < w i)
    (spectrumProduct : (A.det : ℂ) = d * ∏ i, χ i)
    (small : ‖d‖^2 * ((∑ i, w i * ‖χ i‖^2) / Fintype.card I) ^ Fintype.card I < ∏ i, w i) :
    A.det = 0 := by
  let y (i : I) := w i * ‖χ i‖^2
  have nonneg (i) : 0 ≤ y i := mul_nonneg (positive i).le (sq_nonneg _)
  have order : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have am := Real.geom_mean_le_arith_mean Finset.univ (fun _ : I => (1:ℝ)) y
    (fun _ _ => zero_le_one) (by simpa using order) (fun i _ => nonneg i)
  simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,one_mul] at am
  have prodBound : (∏ i, y i) ≤ ((∑ i, y i) / Fintype.card I)^Fintype.card I := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => nonneg i) _) am (Fintype.card I)
    rwa [Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun i _ => nonneg i) Fintype.card_pos.ne'] at h
  have estimate := (mul_le_mul_of_nonneg_left prodBound (sq_nonneg ‖d‖)).trans_lt small
  have factor : ‖d‖^2 * (∏ i, y i) = ‖(A.det : ℂ)‖^2 * (∏ i,w i) := by
    simp only [spectrumProduct,norm_mul,norm_prod,mul_pow,y,Finset.prod_mul_distrib,Finset.prod_pow]
    ring
  rw [factor] at estimate
  have weight : 0 < ∏ i, w i := Finset.prod_pos fun i _ => positive i
  have less : ‖(A.det : ℂ)‖^2 < 1 := (mul_lt_mul_iff_left₀ weight).mp (by simpa using estimate)
  rw [Complex.norm_intCast, sq_abs] at less
  have bound : A.det^2 < 1 := by exact_mod_cast less
  by_contra nz
  exact (not_lt_of_ge (Int.add_one_le_iff.mpr (sq_pos_of_ne_zero nz))) bound

end CatLib
