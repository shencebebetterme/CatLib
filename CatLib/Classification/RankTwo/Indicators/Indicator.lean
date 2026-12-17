/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Indicators.NonunitTraceComplement
public import CatLib.Classification.RankTwo.Center.InductionCenter
public import CatLib.TensorCategory.Sphericalization.SignedTrace

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

export CatLib.FusionCenter
  (centerDrinfeld_block forget_inverseTwist_trace endCounit_trace_block
   induction_drinfeld_trace_sum)

export CatLib.FusionCenter
  (unitFamily unitFamily_app_unit unitFamily_app_other endCounitSection
   endCounitSection_counit endCounitSection_trace_zero)

section Induction
variable (k : Type*) [Field k] [IsAlgClosed k]
  {D : Type*} [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]

attribute [local instance] Abelian.hasFiniteBiproducts

-- Retain the original argument names for existing callers.
set_option linter.unusedVariables false in
/-- In rank two, only the complement of the counit section can contribute to
the inverse twist trace of the induced nonunit simple. -/
theorem induction_inverseTrace_complement [RigidCategory (Center D)]
    (p : PivotalStructure D) (r : RibbonStructure (Center D))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (h : Fintype.card (SimpleClass D) = 2)
    (x : SimpleClass D) (hx : x ≠ fusionUnitClass k) :
    let Z := centralInductionObj k x.rep
    let π := endCounit k x.rep ≫ endCounitSection k x.rep
    (r.trace (r.θ.inv.app Z)).asHom.f = (leftQuantumTrace ((𝟙 _ - π) ≫ centerDrinfeld Z)).asHom := by
  exact FusionCenter.induction_inverseTrace_complement k p r ht x hx

end Induction

end CatLib.RankTwo
