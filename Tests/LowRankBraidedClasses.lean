/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:31:20 +08:00
-/
module

import CatLib.Classification.Modular.BraidedCounts

/-! # Classification with no preassigned ribbon structure -/

noncomputable section
open CatLib CategoryTheory CatLib.TensorCategory CatLib.FusionTable
open CatLib.LowRankModular
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v

example : Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} 2) = 6 ∧
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} 3) = 16 ∧
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} 4) = 33 ∧
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} 5) = 22 :=
  exact_nondegenerate_counts

example {n : ℕ} (hi : n ≤ 5) :
    Function.Surjective (ModularRankModel.forgetRibbon.{u} (n := n)) :=
  forgetRibbon_surjective hi

example {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 5) :
    BraidedRankModel.Nondegenerate.Classes.{u,v} n ≃
      Σ i, Quotient (BraidedRealization.nondegenerateSetoid.{u,v} (rows n i).laws) :=
  nondegenerateClasses lo hi


section
variable {n : ℕ} {C D : Type*}
    [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category* D] [FusionCategory ℂ D] [BraidedCategory D]

example (h : Nat.card (SimpleClass C) ≤ 4) : Nonempty (RibbonStructure C) :=
  ribbon_through_four h

example (h : Nat.card (SimpleClass C) ≤ 5) :
    IsMugerNondegenerate C ↔ ∃ r : RibbonStructure C, r.IsModular ℂ :=
  nondegenerate_iff_modular_ribbon h

example (nd : IsMugerNondegenerate C) (rank : Nat.card (SimpleClass C) = 5) :
    ∃! i, Relabels (categoryRule ℂ C) (rows 5 i).table :=
  nondegenerate_unique (by decide) (by decide) nd rank

open BraidedRankModel.Nondegenerate in
example (c : IsMugerNondegenerate C) (d : IsMugerNondegenerate D)
    (rc : Nat.card (SimpleClass C) = n) (rd : Nat.card (SimpleClass D) = n) :
    classOf c rc = classOf d rd ↔ IsBraidedEquivalent ℂ C D :=
  classOf_eq_iff c rc d rd
end

example {ι : Type*} {B : ι → Type*}
    [∀ i, Category* (B i)] [∀ i, FusionCategory ℂ (B i)] [∀ i, BraidedCategory (B i)]
    (nd : ∀ i, IsMugerNondegenerate (B i))
    (rank : ∀ i, Nat.card (SimpleClass (B i)) = 5) :
    Nat.card (Quotient (LinearBraidedEquivalence.familySetoid ℂ B)) = 22 ↔
      ∀ P : BraidedRankModel.Nondegenerate.{u,v} 5,
        ∃ i, IsBraidedEquivalent ℂ (B i) P.val.carrier := by

  have h := (nondegenerate_family_card.{u,v} le_rfl nd rank).2
  rwa [counts_five] at h

#print axioms CatLib.BraidedRankModel.Nondegenerate.classesResize
#print axioms CatLib.BraidedRankModel.Nondegenerate.classOf_eq_iff
#print axioms CatLib.ModularRankModel.card_braided_eq_iff
#print axioms LowRankModular.ribbon_through_five
#print axioms LowRankModular.nondegenerate_unique
#print axioms LowRankModular.exact_nondegenerate_counts
#print axioms LowRankModular.nondegenerate_family_card
