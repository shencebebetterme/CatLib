/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:37:51 +08:00
-/
module

public import CatLib.Models.Haagerup.Dimensions
public import CatLib.FusionCategory.Dimension.BimoduleGram
public import CatLib.FusionCategory.Dimension.SmallModels
public import CatLib.FusionCategory.Dimension.Numbering
public import CatLib.FusionCategory.Dimension.Morita
public import CatLib.FusionCategory.BimoduleMorita
public import CatLib.Models.RankFour.Dimensions

/-! # Four simple bimodules over the Haagerup algebra

In the basis consisting of the unit and the free bimodules on
`1, g, gρ`, four integral vectors have norm one and positive dimension.
The squared dimensions add up to the Morita invariant global dimension.
In particular this realizes a simple of dimension `(1 + √13)/2`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Haagerup
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

def index : Fin 3 → Label := ![0,1,4]
open RankFour.Model

private def coeff : Fin 4 → Fin 3 → ℤ := ![![0,0,0], ![-1,-2,1], ![1,0,0], ![0,1,0]]
private def unitCoeff : Fin 4 → ℤ := ![1,1,-1,0]

theorem free_table : ∀ i j : Fin 3, gram (index i) (index j) =
    !![2,0,1;0,1,2;1,2,6] i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,Fin.sum_univ_succ,index,weight,mult,allows,Matrix.cons_val]

private theorem gram_one (l : Fin 4) :
    (unitCoeff l)^2 + (∑ i, ∑ j, coeff l i * coeff l j *
      (Module.finrank ℂ (line (index i) ⟶ algebra.X ⊗ (line (index j) ⊗ algebra.X)) : ℤ)) +
      2 * unitCoeff l * ∑ i, coeff l i * (Module.finrank ℂ (line (index i) ⟶ algebra.X) : ℤ) = 1 := by
  simp_rw [free_pair,free_table,component]
  fin_cases l <;> norm_num [Fin.sum_univ_three,coeff,unitCoeff,index,weight,Matrix.cons_val]

private theorem dim (l : Fin 4) :
    (unitCoeff l : ℝ) + ∑ i, (coeff l i : ℝ) *
      (fusionFPDim ℂ algebra.X * fusionFPDim ℂ (line (index i))) = haagerupDims l := by
  simp_rw [algebra_dimension,fp]
  fin_cases l <;> norm_num [Fin.sum_univ_three,coeff,unitCoeff,index,dimension,haagerupDims,
    Matrix.cons_val] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]

theorem dimensions_injective : Function.Injective haagerupDims := by
  have r : 1 < Real.sqrt 13 := by norm_num [Real.lt_sqrt]
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [haagerupDims,Matrix.cons_val] at h
  all_goals linarith only [r,h]

local instance : Nonempty (SimpleClass (RightModules algebra.X)) :=
  ⟨SimpleClass.of (RightModules.regular algebra.X)⟩

theorem indecomposable :
    IsIndecomposableSemisimpleAction (C := Category) (M := RightModules algebra.X) :=
  RightModules.indecomposable_of_simple_regular algebra.X
    (RightModules.semisimple_of_fusion ℂ separable) regular_simple

/-- The four-simple Morita partner H₁. -/
abbrev H1 := Bimod algebra algebra

instance h1Fusion : FusionCategory ℂ H1 :=
  bimoduleFusion ℂ algebra separable indecomposable

theorem h1_dimension :
    ∑ i, haagerupDims i ^ 2 = fusionGlobalFPDim (C:=H1) ℂ := by
  have h := (bimoduleMoritaDual ℂ algebra separable indecomposable).globalFPDim
    (RightModules.exactAction_of_separable ℂ algebra.X separable)
  rw [← h,fusionGlobalFPDim_numbering ℂ labels]
  change _ = ∑ i, fusionFPDim ℂ (line i) ^ 2
  simp_rw [fp]
  norm_num [haagerupDims,dimension,Fin.sum_univ_succ,Matrix.cons_val]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]

theorem h1_numbering :
    ∃ e : Fin 4 ≃ SimpleClass H1, ∀ i, fusionFPDim ℂ (e i).rep = haagerupDims i := by
  apply FusionCategory.exists_numbering_of_dimensions ℂ haagerupDims dimensions_injective _ h1_dimension
  intro i
  exact DualModuleCategory.simple_bimodule_of_free_gram ℂ algebra separable
    (fun j => line (index j)) (coeff i) (unitCoeff i) (gram_one i) (dim i) (haagerup_character.positive i)

theorem realized : FusionCategory.Realizes ((1+Real.sqrt 13)/2) := by
  obtain ⟨e,he⟩ := h1_numbering
  exact ⟨H1,inferInstance,h1Fusion,e 1,he 1⟩

end CatLib.Haagerup
