/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:33:40 +08:00
-/
module

public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Analysis.Normed.Ring.Basic

/-! # Bounding algebraic numbers by field norms

If all conjugates of `x` have absolute value at least one, then any nonzero
integral multiple `a = b * x` with `b` integral satisfies `|x| ≤ |N(a)|`.
This applies to modular formal codegrees with `a` the global dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]

/-- A nonzero algebraic integer has nonzero integral norm, hence `|N(x)| ≥ 1`. -/
theorem one_le_abs_fieldNorm {x : K} (ne : x ≠ 0) (h : IsIntegral ℤ x) :
    1 ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ := by
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (z : ℚ) = Algebra.norm ℚ x :=
    IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ h)
  have nz : z ≠ 0 := by
    intro eq
    apply (show Algebra.norm ℚ x ≠ 0 from Algebra.norm_ne_zero_iff.mpr ne)
    rw [← hz,eq,Int.cast_zero]
  rw [← hz,map_intCast,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs nz

/-- Integral divisibility `x ∣ y` between nonzero numbers implies `|N(x)| ≤ |N(y)|`. -/
theorem abs_fieldNorm_le_of_integral_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hi : IsIntegral ℤ (y / x)) :
    ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ y)‖ := by
  have h := one_le_abs_fieldNorm (div_ne_zero hy hx) hi
  apply (le_mul_of_one_le_left (norm_nonneg _) h).trans_eq
  rw [← norm_mul,← map_mul,← map_mul,div_mul_cancel₀ _ hx]

/-- The archimedean size of `x` is bounded by its absolute field norm if every
conjugate has absolute value at least one. -/
theorem le_abs_fieldNorm_of_conjugates (x : K)
    (large : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, 1 ≤ ‖σ (x : ℂ)‖) :
    ‖(x : ℂ)‖ ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ := by
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ,norm_prod]
  have h (φ : K →ₐ[ℚ] ℂ) : 1 ≤ ‖φ x‖ := by
    obtain ⟨σ,e⟩ := extend_complex_embedding K φ
    rw [← e]
    exact large σ
  have atVal : ‖(x : ℂ)‖ = ∏ φ ∈ ({K.val} : Finset (K →ₐ[ℚ] ℂ)), ‖φ x‖ := by
    rw [Finset.prod_singleton]
    rfl
  rw [atVal]
  apply Finset.prod_mono_set_of_one_le₀ h
  exact Finset.subset_univ _

/-- For `x = a / b` with all `|σ x| ≥ 1` and `b` a nonzero algebraic integer,
one has `|x| ≤ |N(a)|`. -/
theorem div_le_abs_fieldNorm {a b : K} (hb : b ≠ 0) (int : IsIntegral ℤ b)
    (large : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, 1 ≤ ‖σ ((a : ℂ) / (b : ℂ))‖) :
    ‖(a : ℂ) / (b : ℂ)‖ ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ a)‖ := by
  apply (le_abs_fieldNorm_of_conjugates (a/b) large).trans
  apply (le_mul_of_one_le_right (norm_nonneg _) (one_le_abs_fieldNorm hb int)).trans_eq
  rw [← norm_mul,← map_mul,← map_mul,div_mul_cancel₀ _ hb]

end CatLib
