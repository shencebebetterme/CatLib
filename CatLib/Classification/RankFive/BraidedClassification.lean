/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:38:33 +08:00
-/
module

public import CatLib.Classification.RankFive.BraidedCatalog
public import CatLib.Classification.RankFive.Integral
public import CatLib.Classification.RankFive.NonintegralDegenerate
public import CatLib.Models.TambaraYamagami.CyclicClasses

/-!
# Classification of the braided fusion rules of rank five

The degenerate branch has seven integral rows, all realized by symmetric
categories, and the even part of SU(2) at level eight. The nondegenerate
branch contributes three additional rows. The cyclic group of order five
occurs in both branches.

The covering results allow arbitrary object and morphism universes. The
existence results give actual representatives with small Hom spaces.
Uniqueness concerns the based ring up to relabeling.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]

/-- Exactly one of the eight rules applies to a degenerate braiding. -/
theorem degenerate_classification (rank : Nat.card (SimpleClass C) = 5)
    (deg : ¬ IsMugerNondegenerate C) :
    ∃! m, m ∈ degenerateModels ∧ Relabels (categoryRule ℂ C) (table m) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  apply unique_model
  by_cases h : IsIntegralFusion (C := C) ℂ
  · obtain ⟨r,e,_⟩ := IntegralRule.coverage rank h
    exact ⟨r.model,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),e⟩
  exact ⟨.adjointSU2Level8,Finset.mem_insert_self _ _,adjointEight_of_degenerate rank deg h⟩

/-- The full braided classification, without a choice of pivotal or ribbon structure. -/
theorem braided_classification (rank : Nat.card (SimpleClass C) = 5) :
    ∃! m, m ∈ braidedModels ∧ Relabels (categoryRule ℂ C) (table m) := by
  apply unique_model
  by_cases nd : IsMugerNondegenerate C
  · obtain ⟨m,h,e⟩ := modular_cover rank nd
    exact ⟨m,Finset.mem_union_right _ h,e⟩
  obtain ⟨m,⟨h,e⟩,_⟩ := degenerate_classification rank nd
  exact ⟨m,Finset.mem_union_left _ h,e⟩

/-- Each degenerate rule occurs with an actual ribbon. -/
theorem mem_degenerateModels_iff (m : Model) :
    m ∈ degenerateModels ↔
      ∃ P : RibbonRealization.{1,0} ℂ (table_laws m), ¬ IsMugerNondegenerate P.C := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with rfl|mem
    · let := BraidedFusionCategory.ofExisting ℂ adjointEight.C
      exact ⟨adjointEight,(adjointEight_iff.mp adjointEight.relabels).2.1⟩
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp mem
    exact r.realized_degenerate
  · rintro ⟨P,deg⟩
    obtain ⟨q,⟨mem,e⟩,_⟩ := degenerate_classification P.rank deg
    exact (eq_of_isomorphic (e.symm.trans P.relabels)) ▸ mem

theorem mem_braidedModels_iff_ribbon (m : Model) :
    m ∈ braidedModels ↔ Nonempty (RibbonRealization.{1,0} ℂ (table_laws m)) := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with d|nd
    · obtain ⟨P,_⟩ := (mem_degenerateModels_iff m).mp d
      exact ⟨P⟩
    obtain ⟨P⟩ := (mem_modularModels_iff m).mp nd
    exact ⟨P.val⟩
  · rintro ⟨P⟩
    obtain ⟨q,⟨mem,e⟩,_⟩ := braided_classification P.rank
    exact (eq_of_isomorphic (e.symm.trans P.relabels)) ▸ mem

theorem mem_braidedModels_iff (m : Model) :
    m ∈ braidedModels ↔ Nonempty (BraidedRealization.{1,0} ℂ (table_laws m)) := by
  rw [mem_braidedModels_iff_ribbon]
  refine ⟨fun ⟨P⟩ => ⟨P.toBraidedRealization⟩,?_⟩
  rintro ⟨P⟩
  obtain ⟨r⟩ := LowRankModular.ribbon_of_rank_le_five P.rank.le
  exact ⟨P,r⟩

/-- The cyclic Tambara–Yamagami row has a tensor realization as well,
despite admitting no braiding. -/
theorem realized_of_braided_or_ty {m : Model} (h : m ∈ braidedModels ∨ m = .tyC4) :
    Nonempty (Realization.{1,0} ℂ (table_laws m)) := by
  rcases h with h|rfl
  · obtain ⟨P⟩ := (mem_braidedModels_iff m).mp h
    exact ⟨P.toRealization⟩
  exact ⟨TambaraYamagami.cyclicFourRow.tensorModel (TambaraYamagami.Cyclic.data (1,1))⟩

end CatLib.RankFive
