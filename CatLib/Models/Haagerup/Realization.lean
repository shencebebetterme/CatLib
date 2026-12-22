/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:37:51 +08:00
-/
module

public import CatLib.Models.Haagerup.Dimensions
public import CatLib.FusionCategory.Dimension.BimoduleGram
public import CatLib.FusionCategory.Dimension.SmallModels

/-! # A simple object of dimension (1 + √13)/2

Use the dual side of the Haagerup subfactor. In bimodules for A = 1 + ρ
the virtual object 1 + Free(gρ) − Free(1) − 2 Free(g) has squared norm
one. The free Gram matrix, in order 1, g, gρ, has rows (2,0,1), (0,1,2)
and (1,2,6).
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
private def sign : Fin 3 → ℤ := ![-1,-2,1]

theorem free_table : ∀ i j : Fin 3, gram (index i) (index j) =
    !![2,0,1;0,1,2;1,2,6] i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,Fin.sum_univ_succ,index,weight,mult,allows,Matrix.cons_val]

private theorem norm : (∑ i, ∑ j, sign i * sign j *
    (Module.finrank ℂ (line (index i) ⟶ algebra.X ⊗ (line (index j) ⊗ algebra.X)) : ℤ)) +
    2 * ∑ i, sign i * (Module.finrank ℂ (line (index i) ⟶ algebra.X) : ℤ) = 0 := by
  simp_rw [free_pair,free_table,component]
  norm_num [Fin.sum_univ_three,sign,index,weight,Matrix.cons_val]

private theorem dim : 1 + ∑ i, (sign i : ℝ) *
    (fusionFPDim ℂ algebra.X * fusionFPDim ℂ (line (index i))) = (1+Real.sqrt 13)/2 := by
  simp_rw [algebra_dimension,fp]
  norm_num [Fin.sum_univ_three,sign,index,dimension,Matrix.cons_val]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]

theorem realized : FusionCategory.Realizes ((1+Real.sqrt 13)/2) := by
  let : Nonempty (SimpleClass (RightModules algebra.X)) :=
    ⟨SimpleClass.of (RightModules.regular algebra.X)⟩
  have irr := RightModules.indecomposable_of_simple_regular algebra.X
    (RightModules.semisimple_of_fusion ℂ separable) regular_simple
  obtain ⟨i,hi⟩ := DualModuleCategory.simple_bimodule_of_free_gram ℂ algebra separable
    (fun j => line (index j)) sign norm dim (by positivity)
  exact ⟨Bimod algebra algebra,inferInstance,bimoduleFusion ℂ algebra separable irr,i,hi⟩

end CatLib.Haagerup
