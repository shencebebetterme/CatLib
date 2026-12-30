/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:06:19 +08:00
-/
module

public import CatLib.Classification.LowRankRules
public import CatLib.Classification.RankFive.RuleRecognition
public import CatLib.Classification.RankFive.UnitaryRealizations
public import CatLib.Models.RankThree.UnitaryRealizations
public import CatLib.FusionCategory.Grothendieck.UnitaryResize
public import CatLib.Classification.RankFive.CategoricalBounds

/-! # Complex realizations of the seventeen rank-five rules

Each row has a categorification with the specified multiplication table.
Together with the classification this computes the quotient of all
complex fusion categories by relabeling of simple classes. The same
test recognizes any numbered table of ranks two through five.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

universe u v

namespace RankFive

/-- A category and an identification of its based Grothendieck ring. -/
def realization (m : Model) : Realization.{1,0} ℂ (table_laws m) :=
  (unitaryRealization m).toRealization

theorem realized (m : Model) : Nonempty (Realization.{1,0} ℂ (table_laws m)) :=
  ⟨realization m⟩

/-- Preserve a supplied numbering, including a unit at an arbitrary index. -/
theorem realized_of_isomorphic {t : FusionTable 5} {u d} (ht : t.Laws u d)
    {m : Model} (e : t.Isomorphic (table m)) :
    Nonempty (Realization.{u,v} ℂ ht) :=
  ⟨((realization m).relabel ht e.symm).resize.{u,v}⟩

theorem eq_of_equivalent {m n : Model}
    (P : Realization ℂ (table_laws m)) (Q : Realization ℂ (table_laws n))
    (h : TensorCategory.IsTensorEquivalent ℂ P.C Q.C) : m = n :=
  entries_separated m n (Entry.relabels_of_tensor (a := entry m) (b := entry n) P Q h)

/-- The input numbering, including the position of the unit, is arbitrary. -/
theorem realization_iff {t : FusionTable 5} {a d} (h : t.Laws a d) :
    Nonempty (Realization.{u,v} ℂ h) ↔ ∃! m, t.Isomorphic (table m) :=
  Entry.realization_iff h entry entries_separated realization fun P => (rank_iff_supported P).mp

/-- All complex fusion categories of rank five up to based-ring isomorphism. -/
def ruleClasses : FusionModel.RuleClasses.{u,v} 5 ≃ Model :=
  Entry.ruleClassesOfModels entry entries_separated rank_iff_supported realization

theorem rule_count : Nat.card (FusionModel.RuleClasses.{u,v} 5) = 17 :=
  (Nat.card_congr ruleClasses).trans (Nat.card_eq_fintype_card.trans model_count)

end RankFive

namespace LowRankRules

/-- Every row admits an intrinsic unitary realization in the specified order. -/
def unitaryRealization : ∀ a : Row, UnitaryRealization.{1,0} (entry a).laws
  | .two 0 => RankTwo.parity_unitary
  | .two 1 => SlTwo.fibonacciUnitary
  | .three i => (RankThree.unitaryRealization i).marked
  | .four i => i.unitaryRealization
  | .five i => RankFive.unitaryRealization i

/-- All thirty-nine entries in ranks two through five are realized. -/
def realization (a : Row) : Realization.{1,0} ℂ (entry a).laws :=
  (unitaryRealization a).toRealization

/-- All thirty-nine rules, without a prior membership hypothesis. -/
def ruleClasses : Quotient (FusionModel.ruleRelation family.{u,v}) ≃ Row :=
  Entry.ruleClassesOfModels entry separated rank_iff_supported realization

theorem rule_count :
    Nat.card (Quotient (FusionModel.ruleRelation family.{u,v})) = 39 :=
  (Nat.card_congr ruleClasses).trans (Nat.card_eq_fintype_card.trans row_counts.1)

variable {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d) (lo : 2 ≤ n) (hi : n ≤ 5)

private theorem cover_at (P : FusionModel ℂ) (r : Nat.card (SimpleClass P.carrier) = n)
    (lo : 2 ≤ n) (hi : n ≤ 5) : Entry.Supported entry P :=
  (rank_iff_supported P).mp ⟨lo.trans r.ge,r.le.trans hi⟩

include lo hi in
theorem realization_iff :
    Nonempty (Realization.{u,v} ℂ h) ↔ ∃! i, Relabels t (entry i).table :=
  Entry.realization_iff h entry separated realization fun P r => cover_at P r lo hi

include lo hi in
theorem candidates_iff :
    (Entry.candidates entry t).Nonempty ↔ Nonempty (Realization.{u,v} ℂ h) :=
  Entry.candidates_iff h entry separated realization fun P r => cover_at P r lo hi

include lo hi in
/-- Testing for categorifiability as a complex fusion category and as a
unitary one gives the same answer in these ranks. This statement concerns
the table. It does not prescribe a dagger on each categorification. -/
theorem unitary_realization_iff :
    Nonempty (UnitaryRealization.{u,v} h) ↔ Nonempty (Realization.{u,v} ℂ h) := by
  refine ⟨fun ⟨P⟩ => ⟨P.toRealization⟩,fun r => ?_⟩
  obtain ⟨i,e,_⟩ := (realization_iff h lo hi).mp r
  exact ⟨((unitaryRealization i).relabel h e.symm).resize.{u,v}⟩

include lo hi in
theorem unitary_candidates_iff :
    (Entry.candidates entry t).Nonempty ↔ Nonempty (UnitaryRealization.{u,v} h) :=
  (candidates_iff h lo hi).trans (unitary_realization_iff h lo hi).symm

end LowRankRules
end CatLib
