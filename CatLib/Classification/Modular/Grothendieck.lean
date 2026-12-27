/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:55:15 +08:00
-/
module

public import CatLib.Classification.Modular.Categorical
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionCategory.Grothendieck.RulesEquiv

@[expose] public section

/-! # Grothendieck classification of prime modular categories in small rank

The list is indexed by the twelve named entries of `PrimeModularRule`.
The classification identifies based rings. It does not single out
associators, braidings, or twists within a given based-ring class.
-/

noncomputable section
namespace CatLib

open CategoryTheory ModularData

variable {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    {r : RibbonStructure C} {s : RibbonStructure D}

namespace RibbonStructure.IsPrimeModular

/-- Every prime complex modular category of rank two through five
categorifies exactly one of the twelve listed based rings. -/
theorem grothendieck_ring_classification (h : r.IsPrimeModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! a : PrimeModularRule, Nonempty (Categorification a.entry.laws.basedRingData ℂ C) := by
  let := SimpleClass.fintype ℂ C
  rw [Nat.card_eq_fintype_card] at lo hi
  simpa only [categorification_iff_relabels] using (h.isStandardRule lo hi).unique

/-- For two such categories a fusion-rule equivalence exists precisely when
the numbers of simples, invertibles and self-dual simples agree. -/
theorem fusionRulesEquiv_iff_signature [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    [DecidableEq (SimpleClass C)] [DecidableEq (SimpleClass D)]
    (hr : r.IsPrimeModular ℂ) (hs : s.IsPrimeModular ℂ)
    (lo : 2 ≤ Fintype.card (SimpleClass C)) (hi : Fintype.card (SimpleClass C) ≤ 5)
    (lo' : 2 ≤ Fintype.card (SimpleClass D)) (hi' : Fintype.card (SimpleClass D) ≤ 5) :
    Nonempty (FusionRulesEquiv ℂ C D) ↔
      ruleSignature (categoryRule ℂ C) = ruleSignature (categoryRule ℂ D) := by
  rw [FusionRulesEquiv.nonempty_iff_relabels]
  refine ⟨fun h => h.ruleSignature_eq, fun e => ?_⟩
  obtain ⟨a, ha⟩ := hr.isStandardRule lo hi
  obtain ⟨b, hb⟩ := hs.isStandardRule lo' hi'
  rw [ha.ruleSignature_eq, hb.ruleSignature_eq, PrimeModularRule.signature_eq,
    PrimeModularRule.signature_eq] at e
  obtain rfl := PrimeModularRule.signature_injective e
  exact ha.trans hb.symm

end RibbonStructure.IsPrimeModular

end CatLib
