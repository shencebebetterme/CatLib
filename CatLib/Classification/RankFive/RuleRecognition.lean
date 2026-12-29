/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:44:13 +08:00
-/
module

public import CatLib.Classification.RankFive.BraidedClassification

/-!
# Finite recognition of arbitrary rank-five tables

All predicates on the right are decidable on the 125 entries.
The input table can have any ordering of its unit and duals.
-/

@[expose] public section
namespace CatLib.RankFive
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {t : FusionTable 5} {u d} (h : t.Laws u d)

theorem braided_realization_iff :
    Nonempty (BraidedRealization.{1,0} ℂ h) ↔
      ∃ m ∈ braidedModels, t.Isomorphic (table m) := by
  constructor
  · rintro ⟨P⟩
    obtain ⟨m,⟨mem,e⟩,_⟩ := braided_classification P.rank
    exact ⟨m,mem,P.relabels.symm.trans e⟩
  · rintro ⟨m,mem,e⟩
    obtain ⟨P⟩ := (mem_braidedModels_iff m).mp mem
    exact ⟨P.relabel h (Relabels.symm e)⟩

theorem ribbon_realization_iff :
    Nonempty (RibbonRealization.{1,0} ℂ h) ↔
      ∃ m ∈ braidedModels, t.Isomorphic (table m) := by
  rw [← braided_realization_iff h]
  refine ⟨fun ⟨P⟩ => ⟨P.toBraidedRealization⟩,?_⟩
  rintro ⟨P⟩
  obtain ⟨r⟩ := LowRankModular.ribbon_of_rank_le_five P.rank.le
  exact ⟨P,r⟩

theorem degenerate_realization_iff :
    (∃ P : BraidedRealization.{1,0} ℂ h, ¬ IsMugerNondegenerate P.C) ↔
      ∃ m ∈ degenerateModels, t.Isomorphic (table m) := by
  constructor
  · rintro ⟨P,deg⟩
    obtain ⟨m,⟨mem,e⟩,_⟩ := degenerate_classification P.rank deg
    exact ⟨m,mem,P.relabels.symm.trans e⟩
  · rintro ⟨m,mem,e⟩
    obtain ⟨P,deg⟩ := (mem_degenerateModels_iff m).mp mem
    exact ⟨P.toBraidedRealization.relabel h (Relabels.symm e),deg⟩

theorem modular_realization_iff :
    Nonempty (RibbonRealization.Modular.{1,0} h) ↔
      ∃ m ∈ modularModels, t.Isomorphic (table m) := by
  constructor
  · rintro ⟨P⟩
    let := BraidedFusionCategory.ofExisting ℂ P.val.C
    have nd := P.val.ribbon.isMugerNondegenerate_of_isModular ℂ P.property
    obtain ⟨m,mem,e⟩ := modular_cover P.val.rank nd
    exact ⟨m,mem,P.val.relabels.symm.trans e⟩
  · rintro ⟨m,mem,e⟩
    obtain ⟨P⟩ := (mem_modularModels_iff m).mp mem
    exact ⟨P.val.relabel h (Relabels.symm e), P.property⟩

end CatLib.RankFive
