/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Cubic.CyclotomicSigned
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Int.Basic

/-! # Trace and norm comparison for the signed formal codegrees -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open IntermediateField Matrix Polynomial
open scoped IntermediateField Matrix

/-- The norm of an unsigned cubic formal codegree equals the positive
constant coefficient of the negated codegree polynomial. -/
theorem Parameters.codegree_norm (P : Parameters) (hc : P.IsCubic) {f : ℂ}
    (root : aeval f (P.codegreePolynomial.map (Int.castRingHom ℚ)) = 0) :
    Algebra.norm ℚ (AdjoinSimple.gen ℚ f) = (P.c : ℚ) := by
  have hm : (P.codegreePolynomial.map (Int.castRingHom ℚ)).Monic := by
    rw [← P.casimir_charpoly]
    exact P.casimirMatrix.charpoly_monic.map _
  have hi : IsIntegral ℚ f := ⟨_,hm,root⟩
  have pol := minpoly.eq_of_irreducible_of_monic hc root hm
  have dg : (minpoly ℚ f).natDegree = 3 := by
    rw [← pol, Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)),
      ← P.casimir_charpoly]
    simp
  rw [← adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    adjoin.powerBasis_dim, adjoin.powerBasis_gen, IntermediateField.minpoly_gen, dg, ← pol]
  norm_num [Parameters.codegreePolynomial]

/-- The sum of the three signed codegrees is the squared Euclidean length
of the coefficient vector of the signed Casimir. -/
theorem SignedCharacter.trace_codegree {k l m n : ℤ} {a : Fin 3 → ℂ}
    (ha : SignedCharacter k l m n a) (hd : a ⬝ᵥ a ≠ 0)
    (L : IntermediateField ℚ ℂ) (gen : L = adjoin ℚ (Set.range a))
    (σ : Fin 3 ≃ (L →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ))
    (hτ : ∀ i (x : L), τ i x = σ i x) :
    (∑ i, τ i (a ⬝ᵥ a)) = ((9 + (l+m)^2 + (k+n)^2 : ℤ) : ℂ) := by
  let d := a ⬝ᵥ a
  let s : ℤ := l+m
  let t : ℤ := k+n
  let B : ℤ := 9+s^2+t^2
  let U : ℤ := 6*s + s^2*m + t^2*l + 2*s*t*k
  let V : ℤ := 6*t + s^2*k + t^2*n + 2*s*t*l
  have cas : d = 3 + (s:ℂ)*a 1 + (t:ℂ)*a 2 := by
    simp only [d, dotProduct, Fin.sum_univ_three, ha.unit, one_mul, s, t, Int.cast_add]
    linear_combination ha.xx + ha.yy
  have mul : d^2 = (B:ℂ) + (U:ℂ)*a 1 + (V:ℂ)*a 2 := by
    rw [cas]
    dsimp only [B,U,V]
    push_cast
    linear_combination (s:ℂ)^2 * ha.xx + (t:ℂ)^2 * ha.yy + 2*(s:ℂ)*t * ha.xy
  have expand : d = (B:ℂ)*(a 0/d) + (U:ℂ)*(a 1/d) + (V:ℂ)*(a 2/d) := by
    rw [ha.unit]
    field_simp [show d ≠ 0 from hd]
    linear_combination mul
  have sum (j : Fin 3) : ∑ i, τ i (a j/d) = if j=0 then 1 else 0 :=
    ha.cubic_columns hd L gen σ τ hτ j
  calc
    (∑ i, τ i d) = ∑ i, τ i ((B:ℂ)*(a 0/d) + (U:ℂ)*(a 1/d) + (V:ℂ)*(a 2/d)) :=
      Finset.sum_congr rfl fun i _ => congrArg (τ i) expand
    _ = _ := by
      simp only [map_add, map_mul, map_intCast, Finset.sum_add_distrib, ← Finset.mul_sum, sum]
      norm_num [B,s,t]

/-- The signed trace lies below the unsigned trace by coefficientwise bounds. -/
theorem signedTrace_le (P : Parameters) {k l m n : ℤ}
    (hk : |k| ≤ P.k) (hl : |l| ≤ P.l) (hm : |m| ≤ P.m) (hn : |n| ≤ P.n) :
    9+(l+m)^2+(k+n)^2 ≤ P.b := by
  have sq {x y : ℤ} {X Y : ℕ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
      (x+y)^2 ≤ ((X:ℤ)+Y)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ (X:ℤ)+Y by positivity)]
    exact (abs_add_le ..).trans (add_le_add hx hy)
  rw [P.b_eq]
  linarith only [sq hl hm, sq hk hn]

/-- For the signed conjugate codegrees, the reciprocal-square sum has the
same expression in the trace and norm as in the unsigned cubic. -/
theorem SignedCharacter.reciprocal_square_sum {k l m n : ℤ} {a : Fin 3 → ℂ}
    (ha : SignedCharacter k l m n a) (hd : a ⬝ᵥ a ≠ 0)
    (L : IntermediateField ℚ ℂ) (gen : L = adjoin ℚ (Set.range a))
    (σ : Fin 3 ≃ (L →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ))
    (hτ : ∀ i (x : L), τ i x = σ i x) :
    let g (i : Fin 3) := τ i (a ⬝ᵥ a)
    (∑ i, (g i)⁻¹ ^ 2) = 1 - 2*(∑ i, g i)/(∏ i, g i) := by
  intro g
  have nz (i : Fin 3) : g i ≠ 0 := (_root_.map_ne_zero _).mpr hd
  have col := ha.cubic_columns hd L gen σ τ hτ 0
  have one : (∑ i, (g i)⁻¹) = 1 := by simpa [g, ha.unit] using col
  calc
    _ = (∑ i, (g i)⁻¹)^2 - 2*(∑ i, g i)/(∏ i, g i) := by
      simp only [Fin.sum_univ_three, Fin.prod_univ_three]
      field_simp [nz]
      ring
    _ = _ := by rw [one,one_pow]

/-- The norm of the signed codegree is a positive integer multiple of the
norm of the unsigned codegree. Positivity is checked on the three real
conjugates. -/
theorem signedNorm_multiple (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (d f : L) (hint : IsIntegral ℤ ((d:ℂ)/(f:ℂ))) {c : ℤ}
    (hc : 0 < c) (fnorm : Algebra.norm ℚ f = (c : ℚ))
    (σ : Fin 3 ≃ (L →ₐ[ℚ] ℂ))
    (hpos : ∀ i, 0 < (σ i d).re ∧ (σ i d).im = 0) :
    ∃ g : ℤ, Algebra.norm ℚ d = (g : ℚ) ∧ 0 < g ∧ c ∣ g ∧ c ≤ g := by
  have hi : IsIntegral ℤ (d/f) :=
    (isIntegral_algebraMap_iff (B := ℂ)).mp (by simpa using hint)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
  change (z : ℚ) = Algebra.norm ℚ (d/f) at hz
  rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, fnorm, ← div_eq_mul_inv] at hz
  have cp : (0 : ℚ) < c := by exact_mod_cast hc
  have dn : Algebra.norm ℚ d = ((c*z : ℤ) : ℚ) := by
    rw [Int.cast_mul, mul_comm]
    exact ((eq_div_iff cp.ne').mp hz).symm
  have normprod : ((Algebra.norm ℚ d : ℚ) : ℂ) = ∏ i, σ i d :=
    (Algebra.norm_eq_prod_embeddings ℚ ℂ d).trans (σ.prod_comp (fun s => s d)).symm
  have real (i) : ((σ i d).re : ℂ) = σ i d :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hpos i).2)
  have pos : (0 : ℝ) < ∏ i, (σ i d).re :=
    Finset.prod_pos (fun i _ => (hpos i).1)
  have cast : ((∏ i, (σ i d).re : ℝ) : ℂ) = ((c*z : ℤ) : ℂ) := by
    simp only [Complex.ofReal_prod, real, ← normprod, dn, Rat.cast_intCast]
  have eq : (∏ i, (σ i d).re) = ((c*z:ℤ) : ℝ) :=
    congrArg Complex.re cast
  have gpos : 0 < c*z := by exact_mod_cast (eq ▸ pos : (0:ℝ) < ((c*z:ℤ) : ℝ))
  have zp : 0 < z := pos_of_mul_pos_right gpos hc.le
  have one : (1 : ℤ) ≤ z := by omega
  exact ⟨c*z, dn, gpos, dvd_mul_right .., by simpa using mul_le_mul_of_nonneg_left one hc.le⟩

end CatLib.RankThree
