/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.RegularTrace
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.Semisimplicity
public import CatLib.FusionCategory.Center.Finiteness
public import CatLib.Classification.RankTwo.Center.InductionCenter
public import CatLib.FusionCategory.Center.FiniteLength
public import CatLib.FusionCategory.Center.Abelian
public import CatLib.FusionCategory.Center.Colimits
public import CatLib.FusionCategory.Center.Limits
public import CatLib.FusionCategory.Center.Linear
public import CatLib.FusionCategory.Center.Rigid
public import CatLib.FusionCategory.Center.TraceUnit
public import CatLib.FusionCategory.Center.Trace
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension
public import CatLib.TensorCategory.Pivotal.PivotalTensor
public import CatLib.Classification.RankTwo.Pivotal.PivotalDimension
public import CatLib.TensorCategory.Sphericalization.SphericalTrace
public import CatLib.Classification.RankTwo.Center.CentralEnd
public import CatLib.FusionCategory.Center.Pivotal
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CatLib CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped Classical

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

export CatLib.FusionCenter
  (regular_trace_unit)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

attribute [local instance] centerRigid

/-- Multiplication of the induction of the unit, defined directly by adjunction. -/
theorem induction_left_unit :
    let A := (inductionAdjunction (C := C) ℂ).1.obj (𝟙_ C)
    ∃ m : A ⊗ A ⟶ A, inductionUnit (C := C) ℂ ▷ A ≫ m = (λ_ A).hom :=
  FusionCenter.induction_left_unit ℂ

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
/-- The Drinfeld center of a pivotal complex fusion category is fusion. -/
theorem centerFusion_of_pivot (p : PivotalStructure C) : IsFusionCategory ℂ (Center C) :=
  fusionCategory_center ℂ C

end CatLib.RankTwo
