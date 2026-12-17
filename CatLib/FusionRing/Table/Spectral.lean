/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.DimensionCharacter
public import CatLib.FusionRing.Dimension.Perron
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # Spectral dimensions of a finite fusion table

We use the transpose of the usual left regular action, so a dimension character,
written as a column vector, is a simultaneous right eigenvector.
-/

@[expose] public section

namespace CatLib.FusionTable

open Matrix CatLib
open scoped ENNReal

variable {n : ℕ}

/-- Transposed left multiplication, acting on columns of character values. -/
def characterMatrix (t : CatLib.FusionTable n) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun j k => (t i j k : ℝ)

/-- The Frobenius–Perron dimension of a label is the spectral radius of its fusion matrix. -/
noncomputable def fpDim (t : CatLib.FusionTable n) (i : Fin n) : ℝ :=
  (spectralRadius ℂ ((characterMatrix t i).map Complex.ofReal)).toReal

/-- The sum of squares of the Frobenius–Perron dimensions of the simple labels. -/
noncomputable def globalFPDim (t : CatLib.FusionTable n) : ℝ := ∑ i, (t.fpDim i) ^ 2

theorem fpDim_nonneg (t : CatLib.FusionTable n) (i : Fin n) : 0 ≤ t.fpDim i :=
  ENNReal.toReal_nonneg

private theorem mem_spectrum_iff {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ M ↔ ∃ w : Fin n → ℂ, w ≠ 0 ∧ M *ᵥ w = μ • w := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨w, hw, hw0⟩ := h.exists_hasEigenvector
    exact ⟨w, hw0, Module.End.mem_eigenspace_iff.mp hw⟩
  · rintro ⟨w, hw, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := w) ⟨Module.End.mem_eigenspace_iff.mpr he, hw⟩

private theorem radius_le {M : Matrix (Fin n) (Fin n) ℂ} {r : ℝ}
    (h : ∀ μ ∈ spectrum ℂ M, ‖μ‖ ≤ r) : spectralRadius ℂ M ≤ ENNReal.ofReal r := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (h μ hμ)

/-- A strictly positive dimension character computes the spectral radius of each
fusion matrix. -/
theorem DimensionCharacter.fpDim_eq {t : CatLib.FusionTable n} {d : Fin n → ℝ}
    (h : t.DimensionCharacter d) (i : Fin n) : t.fpDim i = d i := by
  let A := characterMatrix t i
  have hr : A *ᵥ d = d i • d := funext fun j => (h.map_mul i j).symm
  have hupper : spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal (d i) := by
    apply radius_le
    intro μ hμ
    obtain ⟨w, hw, he⟩ := mem_spectrum_iff.mp hμ
    exact norm_eigenvalue_le_of_positive_eigenvector A
      (fun j k => Nat.cast_nonneg _) h.positive hr hw he
  have hs : (d i : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    apply mem_spectrum_iff.mpr
    refine ⟨fun j => (d j : ℂ), ?_, ?_⟩
    · intro hz
      exact (Complex.ofReal_ne_zero.mpr (h.positive i).ne') (congrFun hz i)
    · funext j
      change (∑ k, (A j k : ℂ) * (d k : ℂ)) = (d i : ℂ) * d j
      exact_mod_cast (h.map_mul i j).symm
  have hlower : ENNReal.ofReal (d i) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    calc
      ENNReal.ofReal (d i) = (‖(d i : ℂ)‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        simp only [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.positive i)]
      _ ≤ _ := le_iSup₂_of_le (d i : ℂ) hs le_rfl
  change (spectralRadius ℂ (A.map Complex.ofReal)).toReal = _
  rw [le_antisymm hupper hlower, ENNReal.toReal_ofReal (h.positive i).le]

/-- A positive dimension character computes the global dimension from its simple values. -/
theorem DimensionCharacter.globalFPDim_eq {t : FusionTable n} {d : Fin n → ℝ}
    (h : t.DimensionCharacter d) : t.globalFPDim = ∑ i, d i ^ 2 :=
  Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h.fpDim_eq i)

/-- A positive integer weight with row sums bounded by `B` times the weight
certifies an upper bound for the spectral dimension, even without a character. -/
theorem fpDim_le_of_rowBound (t : CatLib.FusionTable n) (i : Fin n) (w : Fin n → ℕ) (B : ℕ)
    (hw : ∀ k, 0 < w k) (hB : ∀ j, ∑ k, t i j k * w k ≤ B * w j) : t.fpDim i ≤ B := by
  let A := (characterMatrix t i).map Complex.ofReal
  have hr : spectralRadius ℂ A ≤ ENNReal.ofReal (B : ℝ) := by
    apply radius_le
    intro μ hμ
    obtain ⟨v, hv, he⟩ := mem_spectrum_iff.mp hμ
    apply norm_eigenvalue_le_of_row_bound (characterMatrix t i) (fun _ _ => Nat.cast_nonneg _)
      (x := fun k => (w k : ℝ)) (fun k => by exact_mod_cast hw k) _ hv he
    intro j
    change ∑ k, (t i j k : ℝ) * w k ≤ (B : ℝ) * w j
    exact_mod_cast hB j
  simpa only [fpDim, ENNReal.toReal_ofReal (Nat.cast_nonneg B)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hr

/-- Integer upper bounds on the weighted row sums of each simple multiplication matrix
give an upper bound on the sum of the squares of their spectral radii. -/
theorem globalFPDim_le_of_rowBounds (t : CatLib.FusionTable n) (w b : Fin n → ℕ)
    (hw : ∀ k, 0 < w k) (hb : ∀ i j, ∑ k, t i j k * w k ≤ b i * w j) :
    t.globalFPDim ≤ (∑ i, b i ^ 2 : ℕ) := by
  push_cast
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (t.fpDim_nonneg i) (t.fpDim_le_of_rowBound i w (b i) hw (hb i)) 2

/-- The maximum over rows of the weighted row sum divided by the row weight,
rounded up to an integer. Certificates use positive weights. -/
def rowBound (t : CatLib.FusionTable n) (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  Finset.univ.sup fun j => ((∑ k, t i j k * w k) + w j - 1) / w j

/-- For positive weights, rounding each weighted row sum up gives an upper
bound for that row of the regular action. -/
theorem weightedRow_le (t : FusionTable n) (w : Fin n → ℕ) (hw : ∀ k, 0 < w k)
    (i j : Fin n) : ∑ k, t i j k * w k ≤ t.rowBound w i * w j := by
  rw [mul_comm, ← ceilDiv_le_iff_le_mul (hw j), Nat.ceilDiv_eq_add_pred_div]
  exact Finset.le_sup (f := fun j => ((∑ k, t i j k * w k) + w j - 1) / w j)
    (Finset.mem_univ j)

/-- A vector of positive integer weights gives a computable upper bound on
the sum of squared spectral radii, using the largest rounded ratio for each label. -/
theorem globalFPDim_le_sum_rowBound_sq (t : FusionTable n) (w : Fin n → ℕ)
    (hw : ∀ k, 0 < w k) : t.globalFPDim ≤ (∑ i, (t.rowBound w i) ^ 2 : ℕ) :=
  t.globalFPDim_le_of_rowBounds w (t.rowBound w) hw (t.weightedRow_le w hw)

end CatLib.FusionTable
