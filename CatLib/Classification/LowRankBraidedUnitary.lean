/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:15:19 +08:00
-/
module

public import CatLib.Classification.UnitaryBraidedModels
public import CatLib.Classification.LowRankUnitary

/-! # Braided unitarizability through rank five

The given braiding survives the comparison. For a prescribed ribbon
we characterize when its twist also survives, and the modular case
preserves nonsingularity of the S-matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankRules
open CategoryTheory FusionTable TensorCategory GradedHilbert FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
universe u v

theorem braidedUnitary_iff {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (hi : Nat.card (SimpleClass C) ≤ 5) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : UnitaryBraidedFusionCategory D),
      IsBraidedEquivalent ℂ D C) ↔ IsPseudoUnitary C :=
  (UnitaryModel.nonempty_iff_braided C).symm.trans (unitaryModel_iff hi)

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (r : RibbonStructure C)

theorem ribbonUnitary_iff (hi : Nat.card (SimpleClass C) ≤ 5) :
    (∃ (D : Type u) (_ : Category.{v} D) (U : UnitaryRibbonFusionCategory D),
      RibbonStructure.EquivalentOver ℂ U.ribbon r) ↔ PositiveRibbon r := by
  rw [← UnitaryModel.nonempty_iff_ribbon,unitaryModel_iff hi]
  exact ⟨And.right,fun p => ⟨pseudoUnitary_iff_positiveRibbon.mpr ⟨r,p⟩,p⟩⟩

theorem modularUnitary_iff (hi : Nat.card (SimpleClass C) ≤ 5) :
    (∃ (D : Type u) (_ : Category.{v} D) (U : UMTC D),
      RibbonStructure.EquivalentOver ℂ U.ribbon r) ↔ PositiveRibbon r ∧ r.IsModular ℂ := by
  rw [← UnitaryModel.nonempty_iff_modular,UnitaryModel.nonempty_iff_ribbon.{u,v},
    ribbonUnitary_iff r hi]

end CatLib.LowRankRules
