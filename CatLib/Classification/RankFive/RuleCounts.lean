/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:41:54 +08:00
-/
module

public import CatLib.Classification.FusionRuleQuotient
public import CatLib.Classification.RankFive.BraidedClassification

/-!
# Exact counts of rank-five fusion rules of braided categories

These are quotients of actual categories by relabeling of the fusion
multiplicities. Objects and morphisms may live in independent universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v

def entry (m : Model) : Entry := .ofLaws (table_laws m)

theorem entries_separated : Entry.Separated entry :=
  fun _ _ h => eq_of_isomorphic h

theorem entries_restricted (s : Finset Model) :
    Entry.Separated (fun m : s => entry m.val) :=
  fun _ _ h => Subtype.ext (entries_separated _ _ h)

/-- Every braided rule has a representative in any pair of universes. -/
def braidedRules :
    Quotient (BraidedRankModel.ruleSetoid.{u,v} 5) ≃ ↥braidedModels := by
  refine Entry.braidedRuleClasses entry entries_separated (fun _ => rfl) ?_
    (fun m => (mem_braidedModels_iff m).symm)
  intro P
  obtain ⟨m,⟨_,h⟩,_⟩ := braided_classification P.rank
  exact ⟨m,h⟩

def degenerateRules :
    Quotient (BraidedRankModel.Degenerate.ruleSetoid.{u,v} 5) ≃ ↥degenerateModels := by
  refine Entry.ruleClassesEquiv (X := BraidedRankModel.Degenerate.{u,v} 5)
    (fun P => categoryRule ℂ P.val.carrier) _ (entries_restricted _) ?_ ?_
  · intro P
    obtain ⟨m,⟨mem,h⟩,_⟩ := degenerate_classification P.val.rank P.property
    exact ⟨⟨m,mem⟩,h⟩
  · rintro ⟨m,mem⟩
    obtain ⟨P,deg⟩ := (mem_degenerateModels_iff m).mp mem
    obtain ⟨Q,⟨e⟩⟩ := BraidedRankModel.exists_model_in.{u,v} P.rank
    have d : ¬ IsMugerNondegenerate Q.carrier := fun nd =>
      deg (IsMugerNondegenerate.of_equivalence e.equiv.functor nd)
    exact ⟨⟨Q,d⟩,(BraidedRankModel.relabels e).trans P.relabels⟩

def nondegenerateRules :
    Quotient (BraidedRankModel.Nondegenerate.ruleSetoid.{u,v} 5) ≃ ↥modularModels := by
  refine Entry.ruleClassesEquiv (X := BraidedRankModel.Nondegenerate.{u,v} 5)
    (fun P => categoryRule ℂ P.val.carrier) _ (entries_restricted _) ?_ ?_
  · intro P
    obtain ⟨m,mem,h⟩ := modular_cover P.val.rank P.property
    exact ⟨⟨m,mem⟩,h⟩
  · rintro ⟨m,mem⟩
    obtain ⟨P⟩ := (mem_modularModels_iff m).mp mem
    let := BraidedFusionCategory.ofExisting ℂ P.val.C
    have nd := P.val.ribbon.isMugerNondegenerate_of_isModular ℂ P.property
    obtain ⟨Q,⟨e⟩⟩ := BraidedRankModel.Nondegenerate.exists_model_in.{u,v} nd P.val.rank
    exact ⟨Q,(BraidedRankModel.relabels e).trans P.val.relabels⟩

theorem rule_counts :
    Nat.card (Quotient (BraidedRankModel.ruleSetoid.{u,v} 5)) = 11 ∧
    Nat.card (Quotient (BraidedRankModel.Degenerate.ruleSetoid.{u,v} 5)) = 8 ∧
    Nat.card (Quotient (BraidedRankModel.Nondegenerate.ruleSetoid.{u,v} 5)) = 4 := by
  rw [Nat.card_congr braidedRules, Nat.card_congr degenerateRules,
    Nat.card_congr nondegenerateRules]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact ⟨model_counts.2.2.2,model_counts.2.2.1,model_counts.2.1⟩

end CatLib.RankFive
