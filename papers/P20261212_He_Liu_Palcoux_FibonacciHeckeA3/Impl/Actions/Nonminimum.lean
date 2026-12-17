/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Incidence
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-! # Excluding the second loop-free vertex of the rank-ten action

An integral combination of four free modules has squared norm one, but its
dimension is strictly between zero and that of the chosen simple. This rules
out the extra Gram profile when the starting simple has minimum dimension.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Actions
open Matrix
open scoped goldenRatio

def extraProfile : Fin 24 → ℕ :=
  ![1,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,1,0]

variable {ι : Type*} [Fintype ι]

private theorem norm_one (W : ι → ℤ) (norm : W ⬝ᵥ W = 1) (d : ι → ℝ) :
    ∃ j, (∑ i, (W i : ℝ) * d i) = d j ∨ (∑ i, (W i : ℝ) * d i) = -d j := by
  classical
  unfold dotProduct at norm
  obtain ⟨j, mem, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (norm.trans_ne one_ne_zero)
  rw [← Finset.add_sum_erase _ _ mem] at norm
  have pos := lt_of_le_of_ne (mul_self_nonneg (W j)) (Ne.symm nz)
  have nn := Finset.sum_nonneg (s := Finset.univ.erase j)
    (f := fun i => W i * W i) (fun _ _ => mul_self_nonneg _)
  have sq : W j * W j = 1 := by omega
  have h : (∑ i, (W i : ℝ) * d i) = (W j : ℝ) * d j := by
    apply Finset.sum_eq_single_of_mem _ mem
    intro i _ hi
    have b := Finset.single_le_sum (s := Finset.univ.erase j)
      (f := fun k => W k * W k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have z := mul_self_nonneg (W i)
    have e : W i = 0 := eq_zero_of_mul_self_eq_zero (by omega)
    simp [e]
  refine ⟨j, ?_⟩
  rw [h]
  rcases (mul_self_eq_one_iff.mp sq) with eq | eq <;> simp [eq]

/-- The positive weights may be rescaled by any common factor. -/
theorem not_extraProfile (F : Matrix (Fin 24) ι ℤ)
    (gram : ∀ v w, (F * Fᵀ) v w = (weighted extraProfile ((word v).reverse ++ word w) 0 : ℤ))
    (d : ι → ℝ) (m : ι) (min : ∀ i, d m ≤ d i) (pos : 0 < d m)
    (weights : ∀ v, ∑ i, (F v i : ℝ) * d i = φ ^ (word v).length * d m) : False := by
  let W := F 10 + F 3 - F 5 - F 7
  have prod (i j) : F i ⬝ᵥ F j =
      (weighted extraProfile ((word i).reverse ++ word j) 0 : ℤ) := gram i j
  have norm : W ⬝ᵥ W = 1 := by
    simp only [W, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, prod]
    decide +kernel
  have val : (∑ i, (W i : ℝ) * d i) = (φ - 1) * d m := by
    simp only [W, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, weights]
    change φ^3 * d m + φ^1 * d m - φ^2 * d m - φ^2 * d m = _
    linear_combination (φ - 1) * d m * Real.goldenRatio_sq
  have lo : 0 < (φ - 1) * d m :=
    mul_pos (by nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]) pos
  have hi : (φ - 1) * d m < d m :=
    (mul_lt_mul_of_pos_right (show φ - 1 < 1 by nlinarith [Real.goldenRatio_sq]) pos).trans_eq
      (one_mul _)
  obtain ⟨j, eq | eq⟩ := norm_one W norm d <;> linarith [min j]

end CatLib.MoritaClassification.Actions
