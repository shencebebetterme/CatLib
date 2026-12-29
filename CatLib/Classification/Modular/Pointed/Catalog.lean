/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:44:56 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Classes
public import CatLib.Classification.Modular.PrimeModel
import CatLib.TensorCategory.SimpleGroup.Properties

/-! # The pointed entries of the prime modular catalog

Each of the five group fusion rules has several braided and ribbon realizations.
We compare the actual categories attached to the catalog entries. In particular
the numbering stored by a realization is forgotten by both equivalence relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed

open CategoryTheory PointedBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Shape

/-- Index the five group-ring entries of the low-rank catalog. -/
def rule : Shape → PrimeModularRule
  | cyclicTwo => .cyclicTwo
  | cyclicThree => .cyclicThree
  | cyclicFour => .cyclicFour
  | kleinFour => .kleinFour
  | cyclicFive => .cyclicFive

theorem relabels (s : Shape) :
    FusionTable.Relabels s.rule.entry.table (FusionTable.ofMul s.G) := by
  cases s
  · exact PrimeModularRule.cyclicTwo_labels
  · exact PrimeModularRule.cyclicThree_labels
  · exact PrimeModularRule.cyclicFour_labels
  · exact PrimeModularRule.kleinFour_labels
  · exact PrimeModularRule.cyclicFive_labels

theorem rank_rule (s : Shape) : s.rule.entry.rank = s.rank := by
  cases s <;> rfl

theorem bounds (s : Shape) : 2 ≤ s.rank ∧ s.rank ≤ 5 := by cases s <;> decide

/-- Recognition works already for a bare categorification, independently
of whether it carries a braiding or a twist. -/
theorem groupOfSimples (s : Shape) {C : Type*} [Category* C] [FusionCategory ℂ C]
    (h : FusionTable.Relabels (categoryRule ℂ C) s.rule.entry.table) :
    ∃ x : s.G → C, TensorCategory.IsGroupOfSimples x :=
  (TensorCategory.IsGroupOfSimples.nonempty_iff_relabels ℂ).mpr
    (s.relabels.symm.trans h.symm)

theorem realization_group (s : Shape)
    (P : FusionTable.Realization ℂ s.rule.entry.laws) :
    ∃ x : s.G → P.C, TensorCategory.IsGroupOfSimples x := by
  let := SimpleClass.fintype ℂ P.C
  exact s.groupOfSimples ((categorification_iff_relabels ℂ s.rule.entry.laws).mp ⟨P.identification⟩)

theorem pointed (s : Shape) (P : FusionTable.Realization ℂ s.rule.entry.laws) :
    IsPointedTensorCategory (C := P.C) :=
  (s.realization_group P).choose_spec.isPointed

end Shape

theorem Label.catalog (a : Label) :
    FusionTable.Relabels a.1.rule.entry.table (categoryRule ℂ a.Model) :=
  a.1.relabels.trans (a.groupOfSimples.relabels ℂ)

/-- Realize a prime row as an actual model of the corresponding catalog entry. -/
def RibbonLabel.primeModel (a : RibbonLabel) (h : a.label.Prime) :
    PrimeModularRule.Model a.1.rule := by
  let := BraidedFusionCategory.ofExisting ℂ a.label.Model
  exact .ofRule _ (a.prime_iff.mpr h) a.label.catalog

namespace Shape

variable (s : Shape)

/-- Forget the chosen identification of the based ring. -/
def fromCatalog (P : s.rule.Model) : Modular where
  carrier := P.C
  fusion := PointedFusionCategory.ofExisting ℂ P.C (s.pointed P.toRealization)
  ribbon := P.ribbon
  modular := P.prime.1
  lo := by rw [P.rank, s.rank_rule]; exact s.bounds.1
  hi := by rw [P.rank, s.rank_rule]; exact s.bounds.2

theorem fromCatalog_shape (P : s.rule.Model) : (s.fromCatalog P).row.1 = s := by
  let A := s.fromCatalog P
  let := finiteUnits ℂ A.carrier
  obtain ⟨e,_⟩ := (A.row.label.braided_iff A.carrier).mp A.realizes_braided
  obtain ⟨x,hx⟩ := s.realization_group P.toRealization
  obtain ⟨f,_⟩ := hx.exists_mulEquiv (units_groupOfSimples ℂ A.carrier)
  exact eq_of_equiv (s := A.row.1) (t := s) (e.trans f.symm)

def braidedSetoid : Setoid s.rule.Model :=
  (FusionTable.BraidedRealization.braidedSetoid ℂ s.rule.entry.laws).comap
    (fun P : s.rule.Model => P.toBraidedRealization)

def ribbonSetoid : Setoid s.rule.Model :=
  (FusionTable.RibbonRealization.ribbonSetoid ℂ s.rule.entry.laws).comap
    PrimeModularRule.Model.toRibbonRealization

theorem ribbon_classified :
    ClassifiedBy s.ribbonSetoid (fun P => (s.fromCatalog P).row)
      (fun a => a.1 = s ∧ a.label.Prime) where
  exists_iff a := by
    constructor
    · rintro ⟨he,hp⟩
      subst s
      exact ⟨a.primeModel hp, Modular.row_model a⟩
    · rintro ⟨P,rfl⟩
      exact ⟨s.fromCatalog_shape P, (s.fromCatalog P).prime_row.mpr P.prime⟩
  equiv_iff P Q := (s.fromCatalog P).ribbon_iff (s.fromCatalog Q)

theorem braided_classified :
    ClassifiedBy s.braidedSetoid (fun P => (s.fromCatalog P).row.label)
      (fun a => a.1 = s ∧ a.Prime) where
  exists_iff a := by
    constructor
    · intro ha
      obtain ⟨P,hP⟩ := (s.ribbon_classified.exists_iff a.positive).mp ha
      exact ⟨P,congrArg RibbonLabel.label hP⟩
    · rintro ⟨P,rfl⟩
      exact ⟨s.fromCatalog_shape P, (s.fromCatalog P).prime_row.mpr P.prime⟩
  equiv_iff P Q := (s.fromCatalog P).braided_iff (s.fromCatalog Q)

/-- Class counts within one prime catalog entry, ordered as braided and ribbon. -/
def catalogCounts : ℕ × ℕ :=
  (Nat.card (Quotient s.braidedSetoid), Nat.card (Quotient s.ribbonSetoid))

private theorem catalogCounts_eq : s.catalogCounts =
    (Fintype.card {a : Label // a.1 = s ∧ a.Prime},
     Fintype.card {a : RibbonLabel // a.1 = s ∧ a.label.Prime}) := by
  unfold catalogCounts
  rw [Nat.card_congr s.braided_classified.classesEquiv,
    Nat.card_congr s.ribbon_classified.classesEquiv]
  simp only [Nat.card_eq_fintype_card]

/-- The five prime pointed rules are realized. The two rank-four rules
contribute four cyclic and two Klein braided classes. -/
theorem exact_catalog_counts :
    cyclicTwo.catalogCounts = (2,4) ∧
    cyclicThree.catalogCounts = (2,2) ∧
    cyclicFour.catalogCounts = (4,8) ∧
    kleinFour.catalogCounts = (2,5) ∧
    cyclicFive.catalogCounts = (2,2) := by
  simp only [catalogCounts_eq]
  decide +kernel

end Shape
end CatLib.LowRankPointed
