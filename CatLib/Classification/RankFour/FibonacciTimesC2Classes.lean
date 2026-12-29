/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:40:21 +08:00
-/
module

public import CatLib.Classification.Modular.RuleClasses
public import CatLib.Classification.Pointed.TensorClasses
public import CatLib.Classification.Pointed.Realizations
public import CatLib.Classification.RankTwo.FibonacciClasses
public import CatLib.FusionCategory.Fibonacci.PointedDecomposition
public import CatLib.FusionCategory.Fibonacci.PointedProduct

/-! # Tensor, braided and ribbon classes of the rank-four Fibonacci times C₂ rule

Taking the two intrinsic factors identifies each quotient with a product
of rank-two quotients. The inverse is induced by the matrix Deligne product.
In particular these counts do not divide by any additional permutation.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FibonacciTimesC2
open CategoryTheory MonoidalCategory DeligneTensorProduct FusionTable Fibonacci.PointedFactors
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

local notation "H" => Model.fibonacciTimesC2.table_laws
local notation "L" => RankTwo.table_laws 1
local notation "R" => RankTwo.table_laws 0

abbrev TensorModel := Realization.{1,0,0} ℂ H
abbrev BraidedModel := BraidedRealization.{1,0,0} ℂ H
abbrev RibbonModel := RibbonRealization.{1,0,0} ℂ H

/-- Intrinsic subcategories in a numbered realization. -/
def numbering (M : TensorModel) : Fibonacci.PointedFactors M.C := ⟨M.labels,M.table_eq⟩

def tensorFactor (M : TensorModel) (a : Fin 2) : Realization.{1,0,0} ℂ (RankTwo.table_laws a.val) := by
  let := Fintype.ofEquiv _ M.labels
  exact Realization.ofTable ℂ _ ((numbering M).factor a).Category
    ((numbering M).labels a) ((numbering M).factor_table a)

def braidedFactor (M : BraidedModel) (a : Fin 2) :
    BraidedRealization.{1,0,0} ℂ (RankTwo.table_laws a.val) :=
  BraidedRealization.mk (tensorFactor M.toRealization a)
    (braiding := inferInstanceAs (BraidedCategory ((numbering M.toRealization).factor a).Category))

def ribbonFactor (M : RibbonModel) (a : Fin 2) :
    RibbonRealization.{1,0,0} ℂ (RankTwo.table_laws a.val) :=
  let r := M.ribbon.pullback ((numbering M.toRealization).factor a).property.ι
  RibbonRealization.mk (braidedFactor M.toBraidedRealization a) r

abbrev TensorPair := Fibonacci.TensorModel × Realization.{1,0,0} ℂ R
abbrev BraidedPair := Fibonacci.BraidedModel × BraidedRealization.{1,0,0} ℂ R
abbrev RibbonPair := Fibonacci.RibbonModel × RibbonRealization.{1,0,0} ℂ R

def tensorProduct (X : TensorPair) : TensorModel :=
  Realization.ofTable ℂ H (FusionProduct ℂ X.1.C X.2.C)
    (ofProduct X.1 X.2).index (ofProduct X.1 X.2).table

def braidedProduct (X : BraidedPair) : BraidedModel :=
  BraidedRealization.mk (tensorProduct (X.1.toRealization,X.2.toRealization))
    (braiding := inferInstanceAs (BraidedCategory (FusionProduct ℂ X.1.C X.2.C)))

def ribbonProduct (X : RibbonPair) : RibbonModel :=
  RibbonRealization.mk (braidedProduct (X.1.toBraidedRealization,X.2.toBraidedRealization))
    (productRibbon ℂ X.1.ribbon X.2.ribbon)

theorem tensor_same (X Y : TensorPair) :
    ((Realization.tensorSetoid ℂ L).prod (Realization.tensorSetoid ℂ R)).r X Y ↔
      (Realization.tensorSetoid ℂ H).r (tensorProduct X) (tensorProduct Y) := by
  change ((Realization.tensorSetoid ℂ L).r X.1 Y.1 ∧
    (Realization.tensorSetoid ℂ R).r X.2 Y.2) ↔ _
  simp only [Realization.tensorSetoid_iff]
  change _ ↔ TensorCategory.IsTensorEquivalent ℂ
    (FusionProduct ℂ X.1.C X.2.C) (FusionProduct ℂ Y.1.C Y.2.C)
  refine ⟨fun h => tensorCongr h.1 h.2,fun h => ?_⟩
  have p := (ofProduct X.1 X.2).tensor_factor (ofProduct Y.1 Y.2) h
  exact ⟨(tensor_left X.1 X.2).trans ((p 1).trans (tensor_left Y.1 Y.2).symm),
    (tensor_right X.1 X.2).trans ((p 0).trans (tensor_right Y.1 Y.2).symm)⟩

theorem tensor_cover (M : TensorModel) :
    (Realization.tensorSetoid ℂ H).r (tensorProduct (tensorFactor M 1,tensorFactor M 0)) M := by
  let := Fintype.ofEquiv _ M.labels
  exact (Realization.tensorSetoid_iff _ _).mpr (numbering M).tensor_split

/-- Product classification without assuming a pivotal structure or braiding. -/
def tensorClasses :
    Quotient (Realization.tensorSetoid.{1,0,0} ℂ H) ≃
      Quotient (Realization.tensorSetoid.{1,0,0} ℂ L) × Quotient (Realization.tensorSetoid.{1,0,0} ℂ R) :=
  ((Setoid.prodQuotientEquiv _ _).trans (quotientEquivOfCover _ _ tensorProduct tensor_same
    (fun M => ⟨_,tensor_cover M⟩))).symm

theorem card_tensor : Nat.card (Quotient (Realization.tensorSetoid.{1,0,0} ℂ H)) = 4 := by
  rw [Nat.card_congr tensorClasses,Nat.card_prod]
  exact congrArg₂ (· * ·) Fibonacci.card_tensor
    (show Nat.card (Quotient (Realization.tensorSetoid.{1,0,0} ℂ R)) = 2 from
      LowRankPointed.Shape.cyclicTwo.tensor_card)

theorem braided_same (X Y : BraidedPair) :
    ((BraidedRealization.braidedSetoid ℂ L).prod (BraidedRealization.braidedSetoid ℂ R)).r X Y ↔
      (BraidedRealization.braidedSetoid ℂ H).r (braidedProduct X) (braidedProduct Y) := by
  change ((BraidedRealization.braidedSetoid ℂ L).r X.1 Y.1 ∧
    (BraidedRealization.braidedSetoid ℂ R).r X.2 Y.2) ↔ _
  simp only [BraidedRealization.braidedSetoid_iff]
  change _ ↔ TensorCategory.IsBraidedEquivalent ℂ
    (FusionProduct ℂ X.1.C X.2.C) (FusionProduct ℂ Y.1.C Y.2.C)
  refine ⟨fun h => braidedCongr h.1 h.2,fun h => ?_⟩
  have p := (ofProduct X.1.toRealization X.2.toRealization).braided_factor
    (ofProduct Y.1.toRealization Y.2.toRealization) h
  exact ⟨(braided_left X.1.toRealization X.2.toRealization).trans
      ((p 1).trans (braided_left Y.1.toRealization Y.2.toRealization).symm),
    (braided_right X.1.toRealization X.2.toRealization).trans
      ((p 0).trans (braided_right Y.1.toRealization Y.2.toRealization).symm)⟩

theorem braided_cover (M : BraidedModel) :
    (BraidedRealization.braidedSetoid ℂ H).r
      (braidedProduct (braidedFactor M 1,braidedFactor M 0)) M := by
  let := Fintype.ofEquiv _ M.labels
  exact (BraidedRealization.braidedSetoid_iff _ _).mpr (numbering M.toRealization).braided_split

/-- Product classification allowing degenerate braidings. -/
def braidedClasses :
    Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ H) ≃
      Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ L) ×
      Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ R) :=
  ((Setoid.prodQuotientEquiv _ _).trans (quotientEquivOfCover _ _ braidedProduct braided_same
    (fun M => ⟨_,braided_cover M⟩))).symm

theorem card_braided :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ H)) = 16 := by
  rw [Nat.card_congr braidedClasses,Nat.card_prod]
  exact congrArg₂ (· * ·) Fibonacci.card_braided
    (show Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ R)) = 4 from
      LowRankPointed.Shape.cyclicTwo.braided_card)

theorem ribbon_same (X Y : RibbonPair) :
    ((RibbonRealization.ribbonSetoid ℂ L).prod (RibbonRealization.ribbonSetoid ℂ R)).r X Y ↔
      (RibbonRealization.ribbonSetoid ℂ H).r (ribbonProduct X) (ribbonProduct Y) := by
  change (RibbonStructure.EquivalentOver ℂ X.1.ribbon Y.1.ribbon ∧
    RibbonStructure.EquivalentOver ℂ X.2.ribbon Y.2.ribbon) ↔
      RibbonStructure.EquivalentOver ℂ (productRibbon ℂ X.1.ribbon X.2.ribbon)
        (productRibbon ℂ Y.1.ribbon Y.2.ribbon)
  refine ⟨fun h => ribbonCongr h.1 h.2,fun h => ?_⟩
  have p := (ofProduct X.1.toRealization X.2.toRealization).ribbon_factor
    (ofProduct Y.1.toRealization Y.2.toRealization) h
  exact ⟨(ribbon_left X.1.toRealization X.2.toRealization X.1.ribbon X.2.ribbon).trans
      ((p 1).trans (ribbon_left Y.1.toRealization Y.2.toRealization Y.1.ribbon Y.2.ribbon).symm),
    (ribbon_right X.1.toRealization X.2.toRealization X.1.ribbon X.2.ribbon).trans
      ((p 0).trans (ribbon_right Y.1.toRealization Y.2.toRealization Y.1.ribbon Y.2.ribbon).symm)⟩

theorem ribbon_cover (M : RibbonModel) :
    (RibbonRealization.ribbonSetoid ℂ H).r
      (ribbonProduct (ribbonFactor M 1,ribbonFactor M 0)) M := by
  let := Fintype.ofEquiv _ M.labels
  exact (numbering M.toRealization).ribbon_split M.ribbon

/-- Product classification for arbitrary twists of ribbon structures. -/
def ribbonClasses :
    Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ H) ≃
      Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ L) ×
      Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ R) :=
  ((Setoid.prodQuotientEquiv _ _).trans (quotientEquivOfCover _ _ ribbonProduct ribbon_same
    (fun M => ⟨_,ribbon_cover M⟩))).symm

theorem card_ribbon :
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ H)) = 32 := by
  rw [Nat.card_congr ribbonClasses,Nat.card_prod]
  exact congrArg₂ (· * ·) Fibonacci.card_ribbon
    (show Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ R)) = 8 from
      LowRankPointed.Shape.cyclicTwo.ribbon_card.trans (by decide +kernel))

end CatLib.RankFour.FibonacciTimesC2
