/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:13:00 +08:00
-/
module

public import CatLib.Classification.Pointed.Braided
public import CatLib.Classification.Modular.Pointed.Catalog
public import CatLib.Classification.ModelClasses
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
import CatLib.TensorCategory.Ribbon.Pullback
import CatLib.TensorCategory.SimpleGroup.Properties

/-! # All braided and ribbon realizations of the five small group rings

Each model carries an actual identification of its Grothendieck ring.
Equivalence of realizations can change that identification. The resulting
sets of classes recover the form list and the signed list respectively.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Shape
open CategoryTheory PointedBraiding FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (s : Shape)

def braidedModel (i : Fin s.braidedCount) : BraidedRealization.{1,0,0} ℂ s.rule.entry.laws := by
  let := SimpleClass.fintype ℂ (s.BraidedModel i)
  exact { C := s.BraidedModel i
          identification := ((categorification_iff_relabels ℂ s.rule.entry.laws).mpr
            (s.relabels.trans ((s.preGroup i).relabels ℂ)).symm).some }

def ribbonModel (a : s.Signed) : RibbonRealization.{1,0,0} ℂ s.rule.entry.laws :=
  ⟨s.braidedModel a.1,s.preRibbon a⟩

theorem braided_realization (P : BraidedRealization ℂ s.rule.entry.laws) :
    ∃! i, Nonempty (LinearBraidedEquivalence ℂ (s.BraidedModel i) P.C) := by
  let := PointedFusionCategory.ofExisting ℂ P.C (s.pointed P.toRealization)
  obtain ⟨x,hx⟩ := s.realization_group P.toRealization
  obtain ⟨e,_⟩ := hx.exists_mulEquiv (units_groupOfSimples ℂ P.C)
  exact s.preBraided_classification P.C e

theorem ribbon_realization (P : RibbonRealization ℂ s.rule.entry.laws) :
    ∃! a, RibbonStructure.EquivalentOver ℂ (s.preRibbon a) P.ribbon := by
  let := PointedFusionCategory.ofExisting ℂ P.C (s.pointed P.toRealization)
  obtain ⟨x,hx⟩ := s.realization_group P.toRealization
  obtain ⟨e,_⟩ := hx.exists_mulEquiv (units_groupOfSimples ℂ P.C)
  exact s.preRibbon_classification P.C P.ribbon e

/-- Even a degenerate braided realization admits a ribbon structure. -/
theorem admits_ribbon (P : BraidedRealization ℂ s.rule.entry.laws) :
    Nonempty (RibbonStructure P.C) := by
  obtain ⟨i,⟨E⟩,_⟩ := s.braided_realization P
  exact ⟨(s.preRibbon ⟨i,0⟩).pullback E.symm.equiv.functor⟩

theorem all_braided_classified :
    ClassifiedBy (BraidedRealization.braidedSetoid.{1,0,0} ℂ s.rule.entry.laws)
      (fun P => (s.braided_realization P).choose) (fun _ => True) :=
  ClassifiedBy.ofModels (s.braidedModel) (s.braided_realization)

theorem all_ribbon_classified :
    ClassifiedBy (RibbonRealization.ribbonSetoid.{1,0,0} ℂ s.rule.entry.laws)
      (fun P => (s.ribbon_realization P).choose) (fun _ => True) :=
  ClassifiedBy.ofModels (s.ribbonModel) (s.ribbon_realization)

/-- The two normal forms are compatible with forgetting the twist. -/
theorem forget_ribbon (P : RibbonRealization ℂ s.rule.entry.laws) :
    (s.braided_realization P.toBraidedRealization).choose = (s.ribbon_realization P).choose.1 :=
  ((s.braided_realization P.toBraidedRealization).choose_spec.2 _
    (s.ribbon_realization P).choose_spec.1.nonempty).symm

theorem braided_card :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ s.rule.entry.laws)) =
      s.braidedCount :=
  (Nat.card_congr s.all_braided_classified.labelsEquiv).trans (Nat.card_fin _)

theorem ribbon_card :
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ s.rule.entry.laws)) =
      Fintype.card s.Signed :=
  (Nat.card_congr s.all_ribbon_classified.labelsEquiv).trans Nat.card_eq_fintype_card

/-- Count all realizations, irrespective of nondegeneracy or primality. -/
def realizationCounts : ℕ × ℕ :=
  (Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ s.rule.entry.laws)),
   Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ s.rule.entry.laws)))

theorem exact_realization_counts :
    cyclicTwo.realizationCounts = (4,8) ∧
    cyclicThree.realizationCounts = (3,3) ∧
    cyclicFour.realizationCounts = (8,16) ∧
    kleinFour.realizationCounts = (10,30) ∧
    cyclicFive.realizationCounts = (3,3) := by
  simp only [realizationCounts, braided_card, ribbon_card]
  decide +kernel

end CatLib.LowRankPointed.Shape
