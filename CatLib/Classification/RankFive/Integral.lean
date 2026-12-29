/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:35:46 +08:00
-/
module

public import CatLib.Models.RankFive.GroupRepresentations

/-! # The seven integral braided fusion rules of rank five

The rules are distinguished by their global dimensions. All seven are
realized by symmetric categories, using the ordinary finite group
representation models. The classification concerns based fusion rings,
not the tensor equivalence classes of their realizations.
-/

@[expose] public section
namespace CatLib.RankFive.IntegralRule
open CategoryTheory FusionTable
attribute [local instance] BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false

/-- The global dimension of each table is the order of its group. -/
theorem global_dimension (r : IntegralRule) : r.table.globalFPDim = r.order := by
  obtain ⟨e,h⟩ := r.group_table
  rw [← h,← (categoryTable_relabels ℂ e).symm.category_globalFPDim,
    FiniteGroupRepresentations.globalFPDim,card_group]

theorem integral_dimensions (r : IntegralRule) :
    ∀ i, ∃ z : ℤ, r.table.fpDim i = z := by
  obtain ⟨e,h⟩ := r.group_table
  rw [← h]
  exact (categoryTable_relabels ℂ e).symm.integral_iff.mp (integral_of_symmetric_over ℂ)

/-- Recognition by the based fusion ring needs neither braiding nor
a rank assumption on the category with the indicated table. -/
theorem invariants {C : Type*} [Category* C] [FusionCategory ℂ C]
    {r : IntegralRule} (h : Relabels (categoryRule ℂ C) r.table) :
    Nat.card (SimpleClass C) = 5 ∧ IsIntegralFusion (C := C) ℂ ∧
      fusionGlobalFPDim (C := C) ℂ = r.order := by
  obtain ⟨e,_⟩ := h.exists_categoryTable
  exact ⟨(Nat.card_congr e.symm).trans (Nat.card_fin 5),
    h.integral_iff.mpr r.integral_dimensions,h.category_globalFPDim.trans r.global_dimension⟩

/-- Classification of integral braided fusion rules, in both directions. -/
theorem classification {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] :
    (Nat.card (SimpleClass C) = 5 ∧ IsIntegralFusion (C := C) ℂ) ↔
      ∃! r : IntegralRule, Relabels (categoryRule ℂ C) r.table := by
  refine ⟨fun h => coverage h.1 h.2,?_⟩
  rintro ⟨r,h,_⟩
  exact ⟨(invariants h).1,(invariants h).2.1⟩

/-- A symmetric category has integral Frobenius–Perron dimensions,
including in the presence of a nontrivial parity. -/
theorem symmetric_coverage {C : Type*} [Category* C] [FusionCategory ℂ C]
    [SymmetricCategory C] (rank : Nat.card (SimpleClass C) = 5) :
    ∃! r : IntegralRule, Relabels (categoryRule ℂ C) r.table :=
  coverage rank (integral_of_symmetric_over ℂ)

/-- The seven rules also classify finite group representation rings with
five irreducible characters. Their orders distinguish the rings. -/
theorem group_coverage (G : Type) [Group G] [Finite G]
    (classes : Nat.card (ConjClasses G) = 5) :
    ∃! r : IntegralRule, Nat.card G = r.order ∧
      Relabels (categoryRule ℂ (FDRep ℂ G)) r.table := by
  obtain ⟨r,h,unique⟩ := symmetric_coverage
    ((FiniteGroupRepresentations.rank_eq_classNumber G).trans classes)
  have size := (invariants h).2.2
  rw [FiniteGroupRepresentations.globalFPDim] at size
  exact ⟨r,⟨Nat.cast_injective (R := ℝ) size,h⟩,fun s hs => unique s hs.2⟩

end CatLib.RankFive.IntegralRule
