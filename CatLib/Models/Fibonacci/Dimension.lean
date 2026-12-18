/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:18:07 +08:00
-/
module

public import CatLib.Models.Fibonacci.Modular
public import CatLib.Models.Fibonacci.UnitaryModular
public import CatLib.TensorCategory.Unitary.PseudoUnitary
public import CatLib.FusionCategory.Dimension.ComplementaryRetracts

/-! # The two global dimensions of the Fibonacci fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory CategoryTheory.Limits MonoidalCategory Label
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

theorem pseudoUnitary : IsPseudoUnitary Category := by
  apply ribbon.toBraidingTwist.toPivotal.isPseudoUnitary_of_positive ribbon.isSpherical
  intro i
  obtain ⟨d,hd,eq⟩ := GradedHilbert.Recoupled.positive_trace_of_lines recoupling ribbon
    dimension dimension_positive trace_line i.rep
  refine ⟨d,hd,Eq.trans ?_ eq⟩
  apply congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=Category)).symm
  exact End.ext ((ribbon.toBraidingTwist.toPivotal.leftTrace_id i.rep).symm.trans
    (ribbon.leftTrace_eq_trace (𝟙 i.rep)))

theorem tau_square :
    fusionFPDim ℂ tauLine ^ 2 = 1 + fusionFPDim ℂ tauLine := by
  let := SimpleClass.fintype ℂ Category
  rw [sq, ← fusionFPDim_tensor, fusionFPDim_iso ℂ tauTensorTau]
  exact (fusionFPDim_bicone ℂ (BinaryBiproduct.bicone (𝟙_ Category) tauLine)
    biprod.total).trans (by rw [fusionFPDim_unit])

theorem global_dimension :
    fusionGlobalFPDim (C := Category) ℂ = 2 + fusionFPDim ℂ tauLine := by
  let := SimpleClass.fintype ℂ Category
  let labels : Fin 2 ≃ Label :=
    { toFun := ![vacuum,tau]
      invFun := fun a => match a with | vacuum => 0 | tau => 1
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; cases i <;> rfl }
  let e : Fin 2 ≃ SimpleClass Category := labels.trans (GradedVec.simpleClassEquiv ℂ)
  let a : (e 0).rep ≅ (𝟙_ Category) := SimpleClass.repOfIso (GradedVec.line ℂ vacuum)
  let b : (e 1).rep ≅ tauLine := SimpleClass.repOfIso (GradedVec.line ℂ tau)
  rw [fusionGlobalFPDim_numbering ℂ e, Fin.sum_univ_two, fusionFPDim_iso ℂ a,
    fusionFPDim_iso ℂ b, fusionFPDim_unit, tau_square]
  ring

theorem global_polynomial :
    let D := fusionGlobalFPDim (C := Category) ℂ
    D ^ 2 - 5 * D + 5 = 0 := by
  dsimp only
  rw [global_dimension]
  linear_combination tau_square

end CatLib.Fibonacci
