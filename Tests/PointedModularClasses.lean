/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:46:54 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Catalog

/-! # Low-order pointed modular categories, including signed ribbons -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib CatLib.LowRankPointed
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u v

example {C : Type u} [Category.{v} C] [PointedFusionCategory ℂ C] [BraidedCategory C]
    (nd : IsMugerNondegenerate C) (hr : Nat.card (SimpleClass C) = 4) :
    ∃! a : Label, Nonempty (LinearBraidedEquivalence ℂ a.Model C) :=
  braided_classification nd (by omega) (by omega)

example {C : Type u} [Category.{v} C] [PointedFusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) (hm : r.IsModular ℂ) (hr : Nat.card (SimpleClass C) = 5) :
    ∃! a : RibbonLabel, RibbonStructure.EquivalentOver ℂ a.ribbon r :=
  ribbon_classification r hm (by omega) (by omega)

private def semion : RibbonLabel := ⟨.cyclicTwo,0,0⟩
private def signedSemion : RibbonLabel := ⟨.cyclicTwo,0,1⟩

example : Nonempty (LinearBraidedEquivalence ℂ semion.label.Model signedSemion.label.Model) :=
  (Label.braided_iff_eq _ _).mpr rfl

example : ¬ RibbonStructure.EquivalentOver ℂ semion.ribbon signedSemion.ribbon := by
  rw [RibbonLabel.ribbon_iff_eq]
  decide +kernel

private def toricCode : RibbonLabel := ⟨.kleinFour,0,0⟩
private def oppositeSemions : RibbonLabel := ⟨.kleinFour,3,0⟩

example : letI := BraidedFusionCategory.ofExisting ℂ toricCode.label.Model
          toricCode.ribbon.IsPrimeModular ℂ :=
  toricCode.prime_iff.mpr (by decide +kernel)

example : letI := BraidedFusionCategory.ofExisting ℂ oppositeSemions.label.Model
          oppositeSemions.ribbon.IsModular ℂ ∧ ¬ oppositeSemions.ribbon.IsPrimeModular ℂ :=
  ⟨oppositeSemions.modular, fun h => (show ¬ oppositeSemions.label.Prime by decide +kernel)
    (oppositeSemions.prime_iff.mp h)⟩

example : classCounts 4 = (9,23,6,13) := exact_counts.2.2.1
example : Shape.kleinFour.catalogCounts = (2,5) := Shape.exact_catalog_counts.2.2.2.1
example : PrimeModularRule.Model .kleinFour := toricCode.primeModel (by decide +kernel)

#print axioms CatLib.PointedBraiding.ribbon_equivalent_iff_isometry
#print axioms CatLib.LowRankPointed.braided_classification
#print axioms CatLib.LowRankPointed.ribbon_classification
#print axioms CatLib.LowRankPointed.RibbonLabel.prime_iff
#print axioms CatLib.LowRankPointed.exact_counts
#print axioms CatLib.LowRankPointed.Shape.exact_catalog_counts
