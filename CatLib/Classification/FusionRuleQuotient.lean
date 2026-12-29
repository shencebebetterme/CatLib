/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:39:45 +08:00
-/
module

public import CatLib.Classification.Modular.BraidedUniverses
public import CatLib.FusionCategory.Grothendieck.RealizationRules

/-!
# Counting underlying fusion rules of actual categories

A family may have many realizations of a single rule. Comparing its
members by their fusion multiplicities yields a quotient independent
of all choices of labels. An exhaustive separated catalogue computes
that quotient once each entry has a witness.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u v

namespace FusionTable
variable {X : Type*} {I : X → Type*} (N : ∀ x, I x → I x → I x → ℕ)

def ruleSetoid : Setoid X where
  r x y := Relabels (N x) (N y)
  iseqv := ⟨fun _ => .refl _, fun h => h.symm, fun h g => h.trans g⟩

/-- The classifier on the quotient sends an actual category to the
unique matching row. Its inverse needs no preferred realization. -/
def Entry.ruleClassesEquiv {ι : Type*} (rows : ι → Entry) (sep : Separated rows)
    (cover : ∀ x, ∃ i, Relabels (N x) (rows i).table)
    (hit : ∀ i, ∃ x, Relabels (N x) (rows i).table) :
    Quotient (ruleSetoid N) ≃ ι := by
  let f := fun x => (cover x).choose
  have label (x) : Relabels (N x) (rows (f x)).table := (cover x).choose_spec
  have same (x y) : Relabels (N x) (N y) ↔ f x = f y := by
    refine ⟨fun h => sep _ _ ((label x).symm.trans (h.trans (label y))),?_⟩
    intro e
    exact (label x).trans (by rw [e]; exact (label y).symm)
  let F : Quotient (ruleSetoid N) → ι :=
    Quotient.lift f (fun x y h => (same x y).mp h)
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro a b
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep b
    exact fun e => Quotient.sound ((same x y).mpr e)
  · intro i
    obtain ⟨x,h⟩ := hit i
    exact ⟨Quotient.mk _ x,sep (f x) i ((label x).symm.trans h)⟩

end FusionTable

namespace BraidedRankModel

/-- The same fusion rule means the same based ring up to relabeling. -/
def ruleSetoid (n : ℕ) : Setoid (BraidedRankModel.{u,v} n) :=
  FusionTable.ruleSetoid (fun P => categoryRule ℂ P.carrier)

-- Object and morphism universes are independent in the carrier of the subtype.
set_option linter.checkUnivs false in
abbrev Degenerate (n : ℕ) :=
  {P : BraidedRankModel.{u,v} n // ¬ IsMugerNondegenerate P.carrier}

def Degenerate.ruleSetoid (n : ℕ) : Setoid (Degenerate.{u,v} n) :=
  (BraidedRankModel.ruleSetoid n).comap Subtype.val

def Nondegenerate.ruleSetoid (n : ℕ) : Setoid (Nondegenerate.{u,v} n) :=
  (BraidedRankModel.ruleSetoid n).comap Subtype.val

theorem relabels {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [BraidedCategory C] [FusionCategory ℂ D] [BraidedCategory D]
    (E : LinearBraidedEquivalence ℂ C D) :
    Relabels (categoryRule ℂ C) (categoryRule ℂ D) := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  exact FusionRulesEquiv.nonempty_iff_relabels.mp ⟨FusionRulesEquiv.ofEquivalence ℂ E.equiv⟩

/-- Forgetting the associator and braiding descends to braided equivalence classes. -/
def forgetToRule {n : ℕ} :
    Quotient (braidedSetoid.{u,v} n) → Quotient (ruleSetoid.{u,v} n) :=
  Quotient.map id (fun _ _ ⟨E⟩ => relabels E)

theorem forgetToRule_surjective {n : ℕ} :
    Function.Surjective (forgetToRule.{u,v} (n := n)) := by
  intro a
  obtain ⟨P,rfl⟩ := Quotient.exists_rep a
  exact ⟨Quotient.mk _ P,rfl⟩

end BraidedRankModel

/-- Restrict an exhaustive list to the rows that actually support a
braiding. The classification and model construction may be performed
in standard universes and used in any pair of universes. -/
def FusionTable.Entry.braidedRuleClasses {n : ℕ} {ι : Type*} (rows : ι → Entry)
    (sep : Entry.Separated rows) (rank : ∀ i, (rows i).rank = n)
    (cover : ∀ P : BraidedRankModel.{1,0} n,
      ∃ i, Relabels (categoryRule ℂ P.carrier) (rows i).table)
    {ok : ι → Prop} (allowed : ∀ i,
      Nonempty (BraidedRealization.{1,0} ℂ (rows i).laws) ↔ ok i) :
    Quotient (BraidedRankModel.ruleSetoid.{u,v} n) ≃ Subtype ok := by
  have sep' : Entry.Separated (fun i : Subtype ok => rows i.val) :=
    fun _ _ h => Subtype.ext (sep _ _ h)
  refine Entry.ruleClassesEquiv (X := BraidedRankModel.{u,v} n)
    (fun P => categoryRule ℂ P.carrier) _ sep' ?_ ?_
  · intro P
    obtain ⟨Q,⟨E⟩⟩ := BraidedRankModel.exists_model_in.{1,0} P.rank
    obtain ⟨i,h⟩ := cover Q
    let := SimpleClass.fintype ℂ Q.carrier
    obtain ⟨id⟩ := (categorification_iff_relabels ℂ (rows i).laws).mpr h
    have p := (allowed i).mp ⟨{ C := Q.carrier, identification := id }⟩
    exact ⟨⟨i,p⟩,(BraidedRankModel.relabels E).symm.trans h⟩
  · rintro ⟨i,p⟩
    obtain ⟨P⟩ := (allowed i).mpr p
    obtain ⟨Q,⟨E⟩⟩ := BraidedRankModel.exists_model_in.{u,v} (P.rank.trans (rank i))
    exact ⟨Q,(BraidedRankModel.relabels E).trans P.relabels⟩

end CatLib
