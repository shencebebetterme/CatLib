/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.InductionPairedDimension
public import CatLib.Classification.RankTwo.Indicators.IndicatorContraction
public import CatLib.Classification.RankTwo.Center.CenterMaschke
public import CatLib.FusionCategory.Center.DrinfeldIsomorphism
public import CatLib.FusionCategory.Center.Pivotal
public import CatLib.FusionCategory.Center.Rigid
public import CatLib.FusionCategory.Center.TraceUnit
public import CatLib.FusionCategory.Center.Trace
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
public import CatLib.Classification.RankTwo.Pivotal.Radford

/-! # EGNO center and dimension theorems specialized to rank two -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
namespace CatLib.RankTwo
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

set_option linter.unusedVariables false in
/-- A rank-two complex fusion category has nonzero paired global dimension. -/
theorem rankTwo_categoricalDim_ne_zero (h : Fintype.card (SimpleClass C) = 2)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso ℂ s ≠ 0 :=
  FusionCenter.categoricalDimOfIso_ne_zero ℂ s

set_option linter.unusedVariables false in
/-- The Drinfeld center of every rank-two complex fusion category is fusion. -/
theorem centerFusion_of_rankTwo (h : Fintype.card (SimpleClass C) = 2) :
    IsFusionCategory ℂ (Center C) :=
  fusionCategory_center ℂ C

end CatLib.RankTwo
