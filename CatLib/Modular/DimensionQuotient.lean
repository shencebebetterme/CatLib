/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Modular.Verlinde
import Mathlib.Tactic

/-! # The modular dimension quotient in ENO Proposition 8.22

Diagonalizing all fusion matrices places a character in a column of the
S-matrix. For a positive real character, orthogonality forces this column
to be self-dual and identifies the dimension quotient with the square of
an algebraic integer. See [Etingof–Nikshych–Ostrik, Proposition 8.22](https://annals.math.princeton.edu/wp-content/uploads/annals-v162-n2-p01.pdf#page=42).
-/

@[expose] public section

namespace CatLib.ModularDimension

open CatLib
open CatLib.ModularDatum
open scoped Matrix
open Matrix

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] (D : ModularDatum K I)

/-- All nonzero characters of the Verlinde ring occur in the normalized
S-matrix. One column supplies the character on every basis element. -/
theorem exists_column (f : I → K) (hf : f ≠ 0)
    (hmul : ∀ i j, f i * f j = ∑ k, (D.based.coeff i j k : K)*f k) :
    ∃ r, ∀ i, f i = D.S i r / D.S D.vacuum r := by
  let w := f ᵥ* D.S⁻¹
  have recover : w ᵥ* D.S = f := by
    rw [show w = f ᵥ* D.S⁻¹ from rfl, vecMul_vecMul, D.S.nonsing_inv_mul
      (D.S.isUnit_iff_isUnit_det.mp D.invertible_S), vecMul_one]
  obtain ⟨r,hr⟩ : ∃ r, w r ≠ 0 := by
    by_contra! zero
    rw [show w = 0 from funext zero, zero_vecMul] at recover
    exact hf recover.symm
  refine ⟨r,fun i => ?_⟩
  have eigen : f ᵥ* D.fusionMatrix i = f i • f := by
    funext j
    simpa [vecMul, dotProduct, mul_comm] using (hmul i j).symm
  have h : w ᵥ* diagonal (fun r => D.S i r / D.S D.vacuum r) = f i • w := by
    rw [← fusionMatrix_conjugation D i]
    rw [← vecMul_vecMul, ← vecMul_vecMul, recover, eigen, smul_vecMul]
  have hr' := congrFun h r
  rw [vecMul_diagonal] at hr'
  apply mul_left_cancel₀ hr
  simpa [mul_comm] using hr'.symm

/-- The square-sum in a column is zero unless the column is self-dual. -/
theorem column_squares (r : I) :
    (∑ i, D.S i r ^ 2) = (if D.based.dual r = r then 1 else 0) * ∑ i, D.S D.vacuum i ^ 2 := by
  let g := ∑ i, D.S D.vacuum i ^ 2
  have hg : g ≠ 0 := left_ne_zero_of_mul_eq_one (globalDimension_mul_inverseVacuum D)
  have orth := congrArg (fun M : Matrix I I K => M (D.based.dual r) r)
    (D.S.nonsing_inv_mul (D.S.isUnit_iff_isUnit_det.mp D.invertible_S))
  rw [Matrix.mul_apply, Matrix.one_apply] at orth
  have inv (i : I) : D.S⁻¹ (D.based.dual r) i = D.S i r/g := by
    rw [D.symmetric.inv.apply i (D.based.dual r), inverseEntry_eq_dual, D.based.dual_involutive,
      D.symmetric.apply i r]
  apply (div_eq_iff hg).mp
  rw [Finset.sum_div]
  convert orth using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [inv]
  ring

section Complex

variable {I : Type*} [Fintype I] [DecidableEq I] (D : ModularDatum ℂ I)

/-- The positive character selects a self-dual label. Its categorical
dimension squared is the ratio of global dimensions. -/
theorem dimension_quotient_eq_square (f : I → ℝ) (hpos : ∀ i, 0 < f i)
    (hmul : ∀ i j, f i * f j = ∑ k, (D.based.coeff i j k : ℝ)*f k) :
    ∃ r, D.based.dual r = r ∧ (∀ i, (f i : ℂ) = D.S i r / D.S D.vacuum r) ∧
      (∑ i, D.S D.vacuum i ^ 2) / (∑ i, (f i : ℂ)^2) = (D.S D.vacuum r)^2 := by
  have hnon : (fun i => (f i : ℂ)) ≠ 0 := by
    intro h
    have hf := congrFun h D.vacuum
    exact (Complex.ofReal_ne_zero.mpr (hpos _).ne') hf
  obtain ⟨r,hcol⟩ := exists_column D (fun i => (f i : ℂ)) hnon (fun i j => by exact_mod_cast hmul i j)
  have nz : (∑ i, (f i : ℂ)^2) ≠ 0 := by
    let : Nonempty I := ⟨D.vacuum⟩
    exact_mod_cast (Finset.sum_pos (fun i _ => sq_pos_of_pos (hpos i)) Finset.univ_nonempty).ne'
  have scaled : (∑ i, (f i : ℂ)^2)*(D.S D.vacuum r)^2 = ∑ i, D.S i r^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcol, ← mul_pow, div_mul_cancel₀ _ (D.dim_ne_zero _)]
  have hs := column_squares D r
  have dual : D.based.dual r = r := by
    by_contra ne
    simp [ne] at hs
    exact (mul_ne_zero nz (pow_ne_zero _ (D.dim_ne_zero _))) (scaled.trans hs)
  refine ⟨r,dual,hcol,(div_eq_iff nz).mpr ?_⟩
  simp [dual] at hs
  rw [mul_comm]
  exact (scaled.trans hs).symm

/-- Modular case of ENO Proposition 8.22. -/
theorem dimension_quotient_isIntegral (f : I → ℝ) (hpos : ∀ i, 0 < f i)
    (hmul : ∀ i j, f i * f j = ∑ k, (D.based.coeff i j k : ℝ)*f k) :
    IsIntegral ℤ ((∑ i, D.S D.vacuum i ^ 2) / (∑ i, (f i : ℂ)^2)) := by
  obtain ⟨r,_,_,h⟩ := dimension_quotient_eq_square D f hpos hmul
  rw [h]
  have integ := normalizedEntry_isIntegral D r D.vacuum
  rw [D.dim_vacuum,div_one,D.symmetric.apply D.vacuum r] at integ
  exact integ.pow 2

end Complex
end CatLib.ModularDimension
