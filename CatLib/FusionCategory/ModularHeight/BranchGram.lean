/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:01:15 +08:00
-/
module

public import CatLib.FusionCategory.Center.BranchGram
public import CatLib.FusionCategory.ModularHeight.BlockGram
public import CatLib.Modular.VerlindeOver

/-! # Reindexed modular commutation for the branching Gram matrix

A choice of labels for local simples determines a commuting S-matrix
with nonzero vacuum column. For pointed local modules the vacuum column
is constant. These two forms apply respectively to separated sectors
and to sectors grouped by their twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] Abelian.hasFiniteBiproducts
variable {I : Type*}

/-- The vacuum column of a positive ribbon S-matrix consists of the
Frobenius–Perron dimensions of the simples. -/
theorem sMatrix_column {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    (e : I ≃ SimpleClass D) (u : I) (hu : e u = fusionUnitClass ℂ)
    {s : RibbonStructure D} (hs : PositiveRibbon s) (i : I) :
    (s.sMatrix ℂ).submatrix e e i u = (fusionFPDim ℂ (e i).rep : ℂ) := by
  rw [Matrix.submatrix_apply,hu,s.sMatrix_comm ℂ,sMatrix_vacuum_over]
  exact hs (e i)

variable [Fintype I] {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    {r : RibbonStructure C} (hr : PositiveRibbon r) (e : I ≃ SimpleClass (LocalModules A))

include nd hr in
/-- Reindexing the Gram commutation relation by any system of simple labels
preserves both commutation and the vacuum-column formulas. -/
theorem sMatrix_branchGram :
    letI := LocalModules.braidedFusion ℂ A h
    ∀ u : I, e u = fusionUnitClass ℂ →
    ∀ {s : RibbonStructure (LocalModules A)}, PositiveRibbon s →
    let S := (s.sMatrix ℂ).submatrix e e
    let P := fun i => (e i).rep.obj.A
    S * gram P = gram P * S ∧ (∀ i, S i u ≠ 0) ∧
      (IsPointedTensorCategory (C := LocalModules A) → ∀ i, S i u = S u u) := by
  let := LocalModules.braidedFusion ℂ A h
  let := SimpleClass.fintype ℂ (LocalModules A)
  intro u hu s hs
  have col := sMatrix_column e u hu hs
  refine ⟨?_,fun i => ?_,fun pt i => ?_⟩
  · change (s.sMatrix ℂ).submatrix e e * (LocalModules.branchGram A).submatrix e e =
      (LocalModules.branchGram A).submatrix e e * (s.sMatrix ℂ).submatrix e e
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      LocalModules.sMatrix_branchGram nd A h hr hs]
  · rw [col, Complex.ofReal_ne_zero]
    exact (fusionFPDim_rep_pos ℂ (e i)).ne'
  · have one (a : I) := fusionFPDim_rep_of_invertible ℂ (e a) (pt _ inferInstance)
    rw [col,col,one,one]

include nd hr in
/-- The positive ribbon of the ambient category descends to a local ribbon
giving a commuting matrix, without choosing any additional modular data. -/
theorem exists_branchGram :
    letI := LocalModules.braidedFusion ℂ A h
    ∀ u : I, e u = fusionUnitClass ℂ →
    let P := fun i => (e i).rep.obj.A
    ∃ S : Matrix I I ℂ, S * gram P = gram P * S ∧ (∀ i, S i u ≠ 0) ∧
      (IsPointedTensorCategory (C := LocalModules A) → ∀ i, S i u = S u u) := by
  let := LocalModules.braidedFusion ℂ A h
  intro u hu
  exact ⟨_,sMatrix_branchGram nd A h hr e u hu (LocalModules.positiveRibbon A h hr)⟩

end CatLib.ModularHeight
