/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:17:06 +08:00
-/
module

public import CatLib.Classification.Modular.RankClasses
public import CatLib.Classification.RankTwo.FibonacciClasses

/-! # Nondegenerate and modular classes of the Fibonacci ring -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "h" => RankTwo.table_laws 1

/-- Each braided realization automatically admits a ribbon structure. -/
theorem ribbon_nonempty (M : BraidedRealization.Nondegenerate.{1,0} h) :
    Nonempty (RibbonStructure M.val.C) :=
  (numbering M.val.toRealization).ribbon

theorem Numbering.nondegenerate {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] (N : Numbering C) : IsMugerNondegenerate C := by
  obtain ⟨r⟩ := N.ribbon
  let := BraidedFusionCategory.ofExisting ℂ C
  exact r.isMugerNondegenerate_of_isModular ℂ (N.modular r)

theorem nondegenerate (M : BraidedModel) : IsMugerNondegenerate M.C :=
  (numbering M.toRealization).nondegenerate

theorem card_nondegenerate :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} h)) = 4 :=
  (Nat.card_congr (BraidedRealization.nondegenerateClassesEquiv h nondegenerate)).trans card_braided

theorem card_modular :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} h)) = 4 :=
  (Nat.card_congr (RibbonRealization.modularClassesEquiv h
    (fun M => (numbering M.toRealization).modular M.ribbon))).trans card_ribbon

end CatLib.Fibonacci
