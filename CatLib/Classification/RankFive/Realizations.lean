/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:06:19 +08:00
-/
module

public import CatLib.Classification.LowRankRules
public import CatLib.Classification.RankFive.RuleRecognition
public import CatLib.Models.IzumiXu.Equivariantization
public import CatLib.Models.RankFive.LPR12
public import CatLib.Models.RankFive.Lpr24.Unitary
public import CatLib.Models.NearGroupFour.Realization
public import CatLib.Classification.RankFive.CategoricalBounds

/-! # Complex realizations of the seventeen rank-five rules

Each row has a categorification with the specified multiplication table.
The embeddings distinguish the rows inside the quotient of all categories,
including those without a braiding. The count of seventeen is for the
catalogue, with no covering hypothesis imposed on arbitrary tensor categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace RankFive

/-- A category and an identification of its based Grothendieck ring. -/
def realization (m : Model) : Realization.{1,0} ℂ (table_laws m) := by
  by_cases h : m ∈ braidedModels ∨ m = .tyC4
  · exact (realized_of_braided_or_ty h).some
  cases m
  case lpr12 => exact LPR12.realization
  case lpr24 => exact Lpr24.realization
  case izumiEquivariantization => exact IzumiXu.Reflection.realization
  case nearGroupKlein => exact NearGroupFour.realization .klein
  case nearGroupC4 => exact NearGroupFour.realization .cyclic
  all_goals exact (h (by decide +kernel)).elim

theorem realized (m : Model) : Nonempty (Realization.{1,0} ℂ (table_laws m)) :=
  ⟨realization m⟩

/-- Preserve a supplied numbering, including a unit at an arbitrary index. -/
theorem realized_of_isomorphic {t : FusionTable 5} {u d} (ht : t.Laws u d)
    {m : Model} (e : t.Isomorphic (table m)) :
    Nonempty (Realization.{1,0} ℂ ht) :=
  ⟨(realization m).relabel ht e.symm⟩

theorem eq_of_equivalent {m n : Model}
    (P : Realization ℂ (table_laws m)) (Q : Realization ℂ (table_laws n))
    (h : TensorCategory.IsTensorEquivalent ℂ P.C Q.C) : m = n :=
  entries_separated m n (Entry.relabels_of_tensor (a := entry m) (b := entry n) P Q h)

def catalogRules :
    Quotient (FusionModel.ruleRelation (Entry.Supported.{1,0} entry)) ≃ Model :=
  Entry.ruleClasses entry entries_separated (fun _ => Iff.rfl) realization

theorem catalog_count :
    Nat.card (Quotient (FusionModel.ruleRelation (Entry.Supported.{1,0} entry))) = 17 :=
  (Nat.card_congr catalogRules).trans (Nat.card_eq_fintype_card.trans model_count)

end RankFive

namespace LowRankRules

/-- All thirty-nine entries in ranks two through five are realized. -/
def realization : ∀ a : Row, Realization.{1,0} ℂ (entry a).laws
  | .two i =>
    (LowRankModular.realized (by decide : 2 ≤ 2) (by decide) i).some.val.toRealization
  | .three i => RankThree.realization i
  | .four i => i.realization
  | .five i => RankFive.realization i

def catalogRules :
    Quotient (FusionModel.ruleRelation (Entry.Supported.{1,0} entry)) ≃ Row :=
  Entry.ruleClasses entry separated (fun _ => Iff.rfl) realization

theorem catalog_count :
    Nat.card (Quotient (FusionModel.ruleRelation (Entry.Supported.{1,0} entry))) = 39 :=
  (Nat.card_congr catalogRules).trans (Nat.card_eq_fintype_card.trans row_counts.1)

end LowRankRules
end CatLib
