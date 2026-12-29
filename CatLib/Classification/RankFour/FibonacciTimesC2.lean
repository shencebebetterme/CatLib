/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:42:27 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciTimesC2Classes
public import CatLib.Classification.RankTwo.FibonacciModularClasses
public import CatLib.Classification.Pointed.ModularRealizations
public import CatLib.FusionCategory.Deligne.Nondegenerate
public import CatLib.FusionCategory.Frobenius.ModularPullback
public import CatLib.Modular.MugerCriterion

/-! # Nondegenerate and modular realizations of Fibonacci times C₂

The Fibonacci factor is always nondegenerate. The whole product is thus
nondegenerate exactly for the two metric braidings of the pointed factor.
Each of the two braidings has two ribbon lifts, and both signs occur.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory MonoidalCategory DeligneTensorProduct FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

local notation "H" => Model.fibonacciTimesC2.table_laws
local notation "L" => RankTwo.table_laws 1
local notation "R" => RankTwo.table_laws 0

namespace FibonacciTimesC2

theorem admits_ribbon (M : BraidedModel) : Nonempty (RibbonStructure M.C) := by
  obtain ⟨r⟩ := (Fibonacci.numbering (braidedFactor M 1).toRealization).ribbon
  obtain ⟨s⟩ := LowRankPointed.Shape.cyclicTwo.admits_ribbon (braidedFactor M 0)
  obtain ⟨E⟩ := braided_cover M
  let t : RibbonStructure (braidedProduct (braidedFactor M 1,braidedFactor M 0)).C :=
    productRibbon ℂ r s
  exact ⟨t.pullback E.symm.equiv.functor⟩

theorem product_nondegenerate (X : BraidedPair) :
    IsMugerNondegenerate (braidedProduct X).C ↔ IsMugerNondegenerate X.2.C := by
  let := BraidedFusionCategory.ofExisting ℂ X.1.C
  let := BraidedFusionCategory.ofExisting ℂ X.2.C
  exact fusionProduct_nondegenerate_iff ℂ X.1.C X.2.C (Fibonacci.nondegenerate X.1)

theorem nondegenerate_iff (M : BraidedModel) :
    IsMugerNondegenerate M.C ↔ IsMugerNondegenerate (braidedFactor M 0).C := by
  obtain ⟨E⟩ := braided_cover M
  have p := product_nondegenerate (braidedFactor M 1,braidedFactor M 0)
  exact ⟨fun h => p.mp (Frobenius.nondegenerate_pullback ℂ E.equiv h),
    fun h => Frobenius.nondegenerate_pullback ℂ E.symm.equiv (p.mpr h)⟩

private theorem ribbon_test {n : ℕ} {t : FusionTable n} {u d} {h : t.Laws u d}
    (M : RibbonRealization.{1,0,0} ℂ h) : M.ribbon.IsModular ℂ ↔ IsMugerNondegenerate M.C := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  exact M.ribbon.isModular_iff_isMugerNondegenerate

theorem product_modular (X : RibbonPair) :
    (ribbonProduct X).ribbon.IsModular ℂ ↔ X.2.ribbon.IsModular ℂ := by
  rw [ribbon_test,ribbon_test]
  exact product_nondegenerate (X.1.toBraidedRealization,X.2.toBraidedRealization)

theorem modular_iff (M : RibbonModel) :
    M.ribbon.IsModular ℂ ↔ (ribbonFactor M 0).ribbon.IsModular ℂ := by
  rw [ribbon_test,ribbon_test]
  exact nondegenerate_iff M.toBraidedRealization

def nondegenerateProduct (X : Fibonacci.BraidedModel × BraidedRealization.Nondegenerate.{1,0} R) :
    BraidedRealization.Nondegenerate.{1,0} H :=
  ⟨braidedProduct (X.1,X.2.val),(product_nondegenerate _).mpr X.2.property⟩

def modularProduct (X : Fibonacci.RibbonModel × RibbonRealization.Modular.{1,0} R) :
    RibbonRealization.Modular.{1,0} H :=
  ⟨ribbonProduct (X.1,X.2.val),(product_modular _).mpr X.2.property⟩

/-- Every nondegenerate braided class comes from exactly one pair of
a Fibonacci braiding and a nondegenerate order-two braiding. -/
def nondegenerateClasses :
    Quotient (BraidedRealization.nondegenerateSetoid.{1,0} H) ≃
      Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ L) ×
      Quotient (BraidedRealization.nondegenerateSetoid.{1,0} R) :=
  ((Setoid.prodQuotientEquiv _ _).trans (quotientEquivOfCover _ _ nondegenerateProduct
    (fun X Y => braided_same (X.1,X.2.val) (Y.1,Y.2.val))
    (fun M => ⟨(braidedFactor M.val 1,⟨braidedFactor M.val 0,
      (nondegenerate_iff M.val).mp M.property⟩),braided_cover M.val⟩))).symm

/-- Each modular class has an analogous description keeping the full ribbon data. -/
def modularClasses :
    Quotient (RibbonRealization.modularSetoid.{1,0} H) ≃
      Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ L) ×
      Quotient (RibbonRealization.modularSetoid.{1,0} R) :=
  ((Setoid.prodQuotientEquiv _ _).trans (quotientEquivOfCover _ _ modularProduct
    (fun X Y => ribbon_same (X.1,X.2.val) (Y.1,Y.2.val))
    (fun M => ⟨(ribbonFactor M.val 1,⟨ribbonFactor M.val 0,
      (modular_iff M.val).mp M.property⟩),ribbon_cover M.val⟩))).symm

end FibonacciTimesC2

theorem fibonacciTimesC2_ribbon (M : BraidedRealization.Nondegenerate.{1,0} H) :
    Nonempty (RibbonStructure M.val.C) :=
  FibonacciTimesC2.admits_ribbon M.val

theorem fibonacciTimesC2_nondegenerate_count :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} H)) = 8 := by
  rw [Nat.card_congr FibonacciTimesC2.nondegenerateClasses,Nat.card_prod]
  exact congrArg₂ (· * ·) Fibonacci.card_braided
    (show Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} R)) = 2 from
      LowRankPointed.Shape.cyclicTwo.nondegenerate_card)

theorem fibonacciTimesC2_modular_count :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} H)) = 16 := by
  rw [Nat.card_congr FibonacciTimesC2.modularClasses,Nat.card_prod]
  exact congrArg₂ (· * ·) Fibonacci.card_ribbon
    (show Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} R)) = 4 from
      LowRankPointed.Shape.cyclicTwo.modular_card.trans (by decide +kernel))

end CatLib.RankFour
