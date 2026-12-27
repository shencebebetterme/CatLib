/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:15:23 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearThree.Fusion
public import CatLib.Models.WZW.SpecialLinearThree.Phases
public import CatLib.Models.WZW.Invariant
public import CatLib.FusionCategory.MugerTwist
public import CatLib.Modular.MugerCriterion
public import CatLib.FusionCategory.MugerRank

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

theorem integral_nondegenerate : IsMugerNondegenerate Integral := by
  apply integral.nondegenerate_of_twist_sq (RibbonCategory.ribbon (C := S))
  intro i _ h
  obtain ⟨a,rfl⟩ := (quantumModel typeA 4).labels.surjective i
  rw [(quantumModel typeA 4).twistScalar_eq, twist_sq_eq_one_iff] at h
  rw [h]
  exact quantumModel_labels_vacuum typeA 4

theorem integral_rank : Nat.card (SimpleClass Integral) = 5 :=
  (Nat.card_congr integralLabels.symm).trans (Nat.card_fin _)

local instance : BraidedFusionCategory ℂ Integral := BraidedFusionCategory.ofExisting ℂ Integral

theorem integral_prime : integralRibbon.IsPrimeModular ℂ := by
  apply RibbonStructure.isPrimeModular_of_prime_rank
  · exact integralRibbon.isModular_iff_isMugerNondegenerate.mpr integral_nondegenerate
  · rw [integral_rank]
    decide

end CatLib.WZW.SpecialLinearThree
