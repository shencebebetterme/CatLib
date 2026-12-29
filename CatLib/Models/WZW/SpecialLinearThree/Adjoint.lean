/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:15:23 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearThree.Fusion
public import CatLib.Models.WZW.SpecialLinearThree.Phases
public import CatLib.Models.WZW.Invariant
public import CatLib.Classification.RankFive.Modular.AdjointRigidity

@[expose] public section

/-! # Prime modularity of the integral sector of W(sl₃,4) -/

noncomputable section
namespace CatLib.WZW.SpecialLinearThree
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local instance : Fintype (SimpleClass S) := Fintype.ofEquiv _ labels

/-- The full subcategory inherits the quantum-group ribbon. -/
def integralRibbon : RibbonStructure Integral := integral.restrictRibbon (RibbonCategory.ribbon (C := S))

local instance : BraidedFusionCategory ℂ Integral := BraidedFusionCategory.ofExisting ℂ Integral

theorem integral_nondegenerate : IsMugerNondegenerate Integral :=
  AdjointThreeFour.nondegenerate integral_table

theorem integral_rank : Nat.card (SimpleClass Integral) = 5 :=
  (Nat.card_congr integralLabels.symm).trans (Nat.card_fin _)

theorem integral_prime : integralRibbon.IsPrimeModular ℂ :=
  AdjointThreeFour.prime integral_table integralRibbon

end CatLib.WZW.SpecialLinearThree
