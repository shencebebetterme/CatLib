/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:21:24 +08:00
-/
module

public import CatLib.Classification.Modular.Grothendieck
public import CatLib.FusionCategory.Grothendieck.TableRealization

@[expose] public section

/-! # Realizations of the prime low-rank rules

A realization records the category, its ribbon and the actual based-ring
identification. This separates the classification of fusion rules from
the stronger question of classifying braided equivalences.
-/

noncomputable section
namespace CatLib.PrimeModularRule

open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A realization by a prime modular ribbon category. -/
structure Model (a : PrimeModularRule) extends FusionTable.Realization.{1,0,0} ℂ a.entry.laws where
  [braiding : BraidedCategory C]
  ribbon : RibbonStructure C
  prime : letI := BraidedFusionCategory.ofExisting ℂ C
          ribbon.IsPrimeModular ℂ

attribute [instance] Model.braiding

variable {a b : PrimeModularRule}

def Model.ofRule (a : PrimeModularRule) {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (hr : r.IsPrimeModular ℂ)
    (h : FusionTable.Relabels a.entry.table (categoryRule ℂ C)) : Model a := by
  let := SimpleClass.fintype ℂ C
  exact { C := C
          identification := Classical.choice ((categorification_iff_relabels ℂ a.entry.laws).mpr h.symm)
          ribbon := r
          prime := hr }

theorem Model.rank (Q : Model a) : Nat.card (SimpleClass Q.C) = a.entry.rank :=
  (Nat.card_congr Q.identification.indices.symm).trans (Nat.card_fin _)

theorem Model.rule (Q : Model a) : FusionTable.Relabels (categoryRule ℂ Q.C) a.entry.table := by
  let := SimpleClass.fintype ℂ Q.C
  exact (categorification_iff_relabels ℂ a.entry.laws).mp ⟨Q.identification⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem Model.equivalent_iff (Q : Model a) :
    Nonempty (FusionRulesEquiv ℂ C Q.C) ↔
      Nonempty (Categorification a.entry.laws.basedRingData ℂ C) := by
  let := SimpleClass.fintype ℂ C
  rw [FusionRulesEquiv.nonempty_iff_relabels, categorification_iff_relabels]
  exact ⟨fun h => h.trans Q.rule, fun h => h.trans Q.rule.symm⟩

/-- Even without primality on the input, two Grothendieck equivalences
to models in the list must give the same entry. -/
theorem Model.unique (P : Model a) (Q : Model b)
    (h : Nonempty (FusionRulesEquiv ℂ C P.C)) (g : Nonempty (FusionRulesEquiv ℂ C Q.C)) :
    a = b := by
  rw [FusionRulesEquiv.nonempty_iff_relabels] at h g
  exact eq_of_relabels ((P.rule.symm.trans h.symm).trans (g.trans Q.rule))

end CatLib.PrimeModularRule
