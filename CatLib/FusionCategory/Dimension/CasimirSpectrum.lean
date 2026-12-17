/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:59:45 +08:00
-/
module

public import CatLib.FusionRing.Table.PositiveCharacter
public import CatLib.LinearAlgebra.PerronCutoff

/-! # The Perron eigenvalue of the ordinary Casimir matrix -/

@[expose] public section

namespace CatLib.FusionTable

open Matrix

variable {n : ℕ}

/-- Gram sum of the real fusion matrices, in the row-input convention. -/
def realCasimir (t : FusionTable n) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, t.characterMatrix i * (t.characterMatrix i).transpose

theorem realCasimir_symmetric (t : FusionTable n) (i j : Fin n) :
    t.realCasimir i j = t.realCasimir j i := by
  simp only [realCasimir, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [mul_comm]

theorem realCasimir_nonneg (t : FusionTable n) (i j : Fin n) : 0 ≤ t.realCasimir i j := by
  simp only [realCasimir, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, characterMatrix]
  positivity

/-- Self-duality makes every fusion matrix symmetric. The dimension character
is a common eigenvector, so summing their squares gives the global FP dimension. -/
theorem Laws.realCasimir_mulVec {t : FusionTable n} {u : Fin n} (h : t.Laws u id)
    {d : Fin n → ℝ} (hd : t.DimensionCharacter d) :
    t.realCasimir *ᵥ d = t.globalFPDim • d := by
  have tr (i) : (t.characterMatrix i).transpose = t.characterMatrix i := by
    ext j k
    change (t i k j : ℝ) = (t i j k : ℝ)
    exact_mod_cast h.reciprocity i k j
  have act (i) : t.characterMatrix i *ᵥ d = d i • d := funext (fun j => (hd.map_mul i j).symm)
  simp only [realCasimir, tr, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, act, Matrix.mulVec_smul,
    smul_smul, globalFPDim, hd.fpDim_eq, pow_two, Finset.sum_smul]

theorem Laws.posDef_casimir_shift {t : FusionTable n} {u : Fin n} (h : t.Laws u id)
    {limit : ℝ} (hD : t.globalFPDim < limit) :
    (Matrix.diagonal (fun _ : Fin n => limit) - t.realCasimir).PosDef := by
  have hd := h.fpDim_dimensionCharacter
  exact PositiveMatrix.posDef_shift_of_positive_vector t.realCasimir t.fpDim
    t.realCasimir_symmetric t.realCasimir_nonneg hd.positive
    (fun i => congrFun (h.realCasimir_mulVec hd) i) hD

end CatLib.FusionTable
