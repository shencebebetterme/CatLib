/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:21:31 +08:00
-/
module

public import CatLib.Classification.Pointed.Realizations

/-! # All pointed braidings and ribbons at ranks two through five

The families consist of categories of the prescribed rank, independently
of the group of simple classes. In rank four the group itself distinguishes
the cyclic from the Klein rows. The equivalence predicates impose neither
a choice of numbering nor a condition on the Müger center.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed
open CategoryTheory PointedBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev BraidedLabel := Σ s : Shape, Fin s.braidedCount
abbrev SignedLabel := Σ s : Shape, s.Signed

abbrev BraidedLabel.Model (a : BraidedLabel) := a.1.BraidedModel a.2

def SignedLabel.braided (a : SignedLabel) : BraidedLabel := ⟨a.1,a.2.1⟩

def SignedLabel.ribbon (a : SignedLabel) : RibbonStructure a.braided.Model := a.1.preRibbon a.2

theorem BraidedLabel.rank_model (a : BraidedLabel) :
    Nat.card (SimpleClass a.Model) = a.1.rank :=
  (Nat.card_congr (a.1.preGroup a.2).labels.symm).trans a.1.card

/-- Classification at fixed group assembles into classification at fixed
rank because the five groups are pairwise nonisomorphic. -/
private theorem by_group (H : Type*) [Group H] [Finite H] (lo : 2 ≤ Nat.card H)
    (hi : Nat.card H ≤ 5) {I : Shape → Type} (R : (s : Shape) → I s → Prop)
    (fixed : ∀ s, (s.G ≃* H) → ∃! i, R s i)
    (detected : ∀ s i, R s i → Nonempty (s.G ≃* H)) :
    ∃! a : Sigma I, R a.1 a.2 := by
  obtain ⟨s,⟨e⟩⟩ := Shape.exists_equiv H lo hi
  obtain ⟨i,h,u⟩ := fixed s e
  refine ⟨⟨s,i⟩,h,?_⟩
  rintro ⟨t,j⟩ h'
  obtain ⟨f⟩ := detected t j h'
  have he : t = s := Shape.eq_of_equiv (f.trans e.symm)
  subst t
  exact congrArg (Sigma.mk s) (u j h')

section Abstract

variable (C : Type*) [Category* C] [PointedFusionCategory ℂ C] [BraidedCategory C]

theorem BraidedLabel.rank_of_equivalent {a : BraidedLabel}
    (h : Nonempty (LinearBraidedEquivalence ℂ a.Model C)) :
    a.1.rank = Nat.card (SimpleClass C) := by
  let := finiteUnits ℂ C
  obtain ⟨e,_⟩ := (a.1.preBraided_iff C a.2).mp h
  exact a.1.card.symm.trans ((Nat.card_congr e.toEquiv).trans (card_units C))

/-- Every pointed braided fusion category in this range is equivalent to
exactly one of the 28 premetric rows. -/
theorem all_braided_classification (lo : 2 ≤ Nat.card (SimpleClass C))
    (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! a : BraidedLabel, Nonempty (LinearBraidedEquivalence ℂ a.Model C) := by
  let := finiteUnits ℂ C
  rw [← card_units C] at lo hi
  exact by_group (Skeleton C)ˣ lo hi (I := fun s => Fin s.braidedCount)
    (fun s i => Nonempty (LinearBraidedEquivalence ℂ (s.BraidedModel i) C))
    (fun s => s.preBraided_classification C)
    (fun s i h => ((s.preBraided_iff C i).mp h).nonempty)

/-- Every pointed ribbon fusion category in this range occurs on one and
only one of the 60 signed premetric rows. -/
theorem all_ribbon_classification (r : RibbonStructure C) (lo : 2 ≤ Nat.card (SimpleClass C))
    (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! a : SignedLabel, RibbonStructure.EquivalentOver ℂ a.ribbon r := by
  let := finiteUnits ℂ C
  rw [← card_units C] at lo hi
  exact by_group (Skeleton C)ˣ lo hi (I := Shape.Signed)
    (fun s a => RibbonStructure.EquivalentOver ℂ (s.preRibbon a) r)
    (fun s => s.preRibbon_classification C r)
    (fun s a h => ((s.preRibbon_iff C r a).mp h).nonempty)

end Abstract

/-- All pointed braided categories at rank `n`. -/
abbrev BraidedAt (n : ℕ) :=
  {P : PointedBraidedFusion ℂ // Nat.card (SimpleClass P.carrier) = n}

/-- The same categories with arbitrary choices of ribbon twists. -/
abbrev RibbonAt (n : ℕ) := Σ P : BraidedAt n, RibbonStructure P.val.carrier

def allBraidedSetoid (n : ℕ) : Setoid (BraidedAt n) :=
  LinearBraidedEquivalence.familySetoid ℂ (fun P : BraidedAt n => P.val.carrier)

def allRibbonSetoid (n : ℕ) : Setoid (RibbonAt n) :=
  RibbonStructure.familySetoid ℂ (C := fun P : RibbonAt n => P.1.val.carrier) Sigma.snd

section Rank
variable {n : ℕ}

def braidedAt (a : {a : BraidedLabel // a.1.rank = n}) : BraidedAt n :=
  ⟨{ carrier := a.val.Model },a.val.rank_model.trans a.property⟩

def ribbonAt (a : {a : SignedLabel // a.1.rank = n}) : RibbonAt n :=
  ⟨braidedAt ⟨a.val.braided,a.property⟩,a.val.ribbon⟩

def allBraidedClasses (lo : 2 ≤ n) (hi : n ≤ 5) :
    Quotient (allBraidedSetoid n) ≃ {a : BraidedLabel // a.1.rank = n} := by
  refine (ClassifiedBy.ofModels (s := allBraidedSetoid n) braidedAt ?_).labelsEquiv
  intro P
  obtain ⟨a,h,u⟩ := all_braided_classification P.val.carrier
    (P.property.symm ▸ lo) (P.property.symm ▸ hi)
  exact ⟨⟨a,(BraidedLabel.rank_of_equivalent _ h).trans P.property⟩,h,
    fun b h' => Subtype.ext (u b.val h')⟩

def allRibbonClasses (lo : 2 ≤ n) (hi : n ≤ 5) :
    Quotient (allRibbonSetoid n) ≃ {a : SignedLabel // a.1.rank = n} := by
  refine (ClassifiedBy.ofModels (s := allRibbonSetoid n) ribbonAt ?_).labelsEquiv
  intro P
  obtain ⟨a,h,u⟩ := all_ribbon_classification P.1.val.carrier P.2
    (P.1.property.symm ▸ lo) (P.1.property.symm ▸ hi)
  exact ⟨⟨a,(BraidedLabel.rank_of_equivalent _ h.nonempty).trans P.1.property⟩,h,
    fun b h' => Subtype.ext (u b.val h')⟩

end Rank

def allCounts (n : ℕ) : ℕ × ℕ :=
  (Nat.card (Quotient (allBraidedSetoid n)),Nat.card (Quotient (allRibbonSetoid n)))

theorem exact_all_counts :
    allCounts 2 = (4,8) ∧ allCounts 3 = (3,3) ∧ allCounts 4 = (18,46) ∧ allCounts 5 = (3,3) := by
  have h (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 5) : allCounts n =
      (Fintype.card {a : BraidedLabel // a.1.rank = n},
       Fintype.card {a : SignedLabel // a.1.rank = n}) := by
    unfold allCounts
    rw [Nat.card_congr (allBraidedClasses lo hi), Nat.card_congr (allRibbonClasses lo hi),
      Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  rw [h 2 (by decide) (by decide),h 3 (by decide) (by decide),
    h 4 (by decide) (by decide),h 5 (by decide) (by decide)]
  decide +kernel

end CatLib.LowRankPointed
