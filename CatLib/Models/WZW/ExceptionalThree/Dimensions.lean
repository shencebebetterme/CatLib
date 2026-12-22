/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:40:04 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Fusion

/-! # Dimensions in the G₂ level-three model -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open Real

def δ := (3 + √21)/2
def dim : I → ℝ := ![1,δ,2+δ,δ,δ,1+δ]

theorem quadratic : δ^2 = 3+3*δ := by
  unfold δ
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]

set_option maxHeartbeats 4000000 in
theorem character : table.DimensionCharacter dim where
  positive i := by fin_cases i <;> norm_num [dim,δ,Matrix.cons_val] <;> positivity
  map_mul i j := by
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_succ,table,dim,Matrix.cons_val] <;> linarith [quadratic]

theorem fp (i : I) : fusionFPDim ℂ (line i) = dim i := by
  rw [line,← categoryTable_fpDim ℂ labels,fusion]
  exact character.fpDim_eq i

theorem positiveRibbon : PositiveRibbon R := quantumModel_positive _ _

theorem ribbon_dim (i : I) : ribbonSimpleDimension R (labels i) = (dim i : ℂ) := by
  rw [positiveRibbon]
  exact congrArg Complex.ofReal (fp i)

theorem global : fusionGlobalFPDim (C:=S) ℂ = 3*(2+δ)^2 := by
  let := Fintype.ofEquiv I labels
  rw [fusionGlobalFPDim_numbering ℂ labels]
  change ∑ i, fusionFPDim ℂ (line i) ^ 2 = _
  simp_rw [fp]
  norm_num [Fin.sum_univ_succ,dim,Matrix.cons_val]
  linarith [quadratic]

end CatLib.WZW.ExceptionalThree
