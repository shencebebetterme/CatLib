/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:50:05 +08:00
-/
module

public import CatLib.Classification.SmallRankRules
public import CatLib.Classification.RankFive.RuleCounts

/-!
# Fusion rules in ranks two through five

The shared catalogue contains the two, five, fifteen and seventeen rows
of the four ranks, respectively. All braided categories in these ranks
are covered. For tensor categories without a braiding the unconditional
covering assertion here goes through rank four.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankRules
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
universe u v

inductive Row where
  | two (i : Fin 2)
  | three (i : RankThree.Model)
  | four (i : RankFour.Model)
  | five (i : RankFive.Model)
  deriving DecidableEq, Fintype

def entry : Row → Entry
  | .two i => LowRankModular.rows 2 i
  | .three i => RankThree.entry i
  | .four i => RankFour.entry i
  | .five i => RankFive.entry i

def rank : Row → ℕ
  | .two _ => 2
  | .three _ => 3
  | .four _ => 4
  | .five _ => 5

theorem entry_rank (a : Row) : (entry a).rank = rank a := by
  cases a with
  | two i => exact LowRankModular.rank (by decide : 2 ≤ 2) (by decide) i
  | _ => rfl

theorem bounds (a : Row) : 2 ≤ (entry a).rank ∧ (entry a).rank ≤ 5 := by
  rw [entry_rank]
  cases a <;> norm_num [rank]

theorem separated : Entry.Separated entry := by
  intro i j e
  have r := Nat.card_congr e.choose
  rw [Nat.card_fin,Nat.card_fin,entry_rank,entry_rank] at r
  cases i <;> cases j <;> norm_num [rank] at r
  · exact congrArg Row.two (LowRankModular.separated (by decide : 2 ≤ 2) (by decide) _ _ e)
  · exact congrArg Row.three (RankThree.entries_separated _ _ e)
  · exact congrArg Row.four (RankFour.entries_separated _ _ e)
  · exact congrArg Row.five (RankFive.entries_separated _ _ e)

def braidAllowed : Row → Bool
  | .two _ => true
  | .three i => decide (i ≠ .evenE6)
  | .four i => i.braidAllowed
  | .five i => decide (i ∈ RankFive.braidedModels)

theorem row_counts : Fintype.card Row = 39 ∧ Fintype.card {a // braidAllowed a} = 25 := by
  decide +kernel

theorem braided_iff (a : Row) :
    Nonempty (BraidedRealization.{1,0} ℂ (entry a).laws) ↔ braidAllowed a := by
  cases a with
  | two i =>
    exact ⟨fun _ => rfl,fun _ => ⟨(LowRankModular.realized
      (by decide : 2 ≤ 2) (by decide) i).some.val.toBraidedRealization⟩⟩
  | three i =>
    rw [braidAllowed,decide_eq_true_eq]
    exact RankThree.braided_realization_iff i
  | four i => exact i.braided_realization_iff
  | five i =>
    rw [braidAllowed,decide_eq_true_eq]
    exact (RankFive.mem_braidedModels_iff i).symm

theorem ribbon_iff (a : Row) :
    Nonempty (RibbonRealization.{1,0} ℂ (entry a).laws) ↔ braidAllowed a := by
  rw [← braided_iff]
  refine ⟨fun ⟨P⟩ => ⟨P.toBraidedRealization⟩,?_⟩
  rintro ⟨P⟩
  obtain ⟨r⟩ := LowRankModular.ribbon_of_rank_le_five (P.rank.le.trans (bounds a).2)
  exact ⟨P,r⟩

/-- Identify the precise tensor family on which the catalogue is exhaustive. -/
theorem supported_iff (P : FusionModel ℂ) :
    Entry.Supported entry P ↔
      (2 ≤ Nat.card (SimpleClass P.carrier) ∧ Nat.card (SimpleClass P.carrier) ≤ 4) ∨
      Entry.Supported RankFive.entry P := by
  constructor
  · rintro ⟨i,h⟩
    have r := (Nat.card_congr h.some.indices.symm).trans (Nat.card_fin _)
    rw [entry_rank] at r
    cases i with
    | five m => exact .inr ⟨m,h⟩
    | _ =>
      left
      rw [r]
      norm_num [rank]
  · rintro (⟨lo,hi⟩|⟨m,h⟩)
    · interval_cases e : Nat.card (SimpleClass P.carrier)
      · obtain ⟨m,w⟩ := (RankTwo.rank_iff_supported P).mp e
        exact ⟨.two m,w⟩
      · obtain ⟨m,w⟩ := (RankThree.rank_iff_supported P).mp e
        exact ⟨.three m,w⟩
      · obtain ⟨m,w⟩ := (RankFour.rank_iff_supported P).mp e
        exact ⟨.four m,w⟩
    exact ⟨.five m,h⟩

/-- No prior choice of pivotal or ribbon structure is needed to identify the row. -/
theorem braided_classification {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] (lo : 2 ≤ Nat.card (SimpleClass C))
    (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! a : {i // braidAllowed i}, Relabels (categoryRule ℂ C) (entry a.val).table := by
  have support : Entry.Supported entry ⟨C⟩ := by
    rw [supported_iff]
    by_cases h : Nat.card (SimpleClass C) ≤ 4
    · exact .inl ⟨lo,h⟩
    right
    obtain ⟨m,⟨_,e⟩,_⟩ := RankFive.braided_classification (C := C) (by omega)
    exact (Entry.supported_iff_relabels _ _).mpr ⟨m,e⟩
  obtain ⟨a,h⟩ := (Entry.supported_iff_relabels _ _).mp support
  obtain ⟨P,⟨E⟩⟩ := BraidedRankModel.exists_model_in.{1,0} (C := C) rfl
  have e := (BraidedRankModel.relabels E).trans h
  let := SimpleClass.fintype ℂ P.carrier
  obtain ⟨d⟩ := (categorification_iff_relabels ℂ (entry a).laws).mpr e
  have ok := (braided_iff a).mp ⟨{ C := P.carrier, identification := d }⟩
  exact ⟨⟨a,ok⟩,h,fun _ w => Subtype.ext (separated _ _ (w.symm.trans h))⟩

-- The two independent category universes meet in the sort of the sigma type.
set_option linter.checkUnivs false in
abbrev BraidedModel := Σ n : Set.Icc (2 : ℕ) 5, BraidedRankModel.{u,v} n.val

def ruleSetoid : Setoid BraidedModel.{u,v} :=
  FusionTable.ruleSetoid (fun P => categoryRule ℂ P.2.carrier)

def braidedRules : Quotient ruleSetoid.{u,v} ≃ {i // braidAllowed i} := by
  have sep : Entry.Separated (fun i : {a // braidAllowed a} => entry i.val) :=
    fun _ _ h => Subtype.ext (separated _ _ h)
  refine Entry.ruleClassesEquiv (X := BraidedModel.{u,v})
    (fun P => categoryRule ℂ P.2.carrier) _ sep ?_ ?_
  · rintro ⟨⟨n,lo,hi⟩,P⟩
    exact (braided_classification (C := P.carrier) (lo.trans P.rank.ge)
      (P.rank.le.trans hi)).exists
  · rintro ⟨i,h⟩
    obtain ⟨P⟩ := (braided_iff i).mpr h
    obtain ⟨Q,⟨E⟩⟩ := BraidedRankModel.exists_model_in.{u,v} P.rank
    exact ⟨⟨⟨_,bounds i⟩,Q⟩,(BraidedRankModel.relabels E).trans P.relabels⟩

theorem braided_count : Nat.card (Quotient ruleSetoid.{u,v}) = 25 :=
  (Nat.card_congr braidedRules).trans (Nat.card_eq_fintype_card.trans row_counts.2)

end CatLib.LowRankRules
