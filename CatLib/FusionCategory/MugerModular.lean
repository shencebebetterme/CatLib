/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:16:35 +08:00
-/
module

public import CatLib.FusionCategory.MugerRibbonSplitting
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.FusionCategory.Grading.TensorSupport
public import CatLib.TensorCategory.Braided.CentralizerDimension

/-! # Modular subcategories and their centralizers in arbitrary characteristic

Müger, *On the structure of modular categories*, Theorem 3.2 and Lemma 3.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)}
  [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

theorem doubleCentralizerOver (nd : IsMugerNondegenerate C) :
    S.centralizer.centralizer = S := by
  apply le_antisymm _ S.le_centralizer_centralizer
  have h : (⊤ : ClosedSimpleClasses k C).centralizer ≤ S := by
    rw [(isMugerNondegenerate_iff_centralizer_top k).mp nd]
    exact S.trivial_le
  rw [← property_le_iff, centralizer, centralizerClasses_property, property_top] at h
  rw [← property_le_iff, centralizer, centralizerClasses_property, centralizer,
    centralizerClasses_property, S.isTensor.double_centralizer k]
  exact IsTensorSubcategory.join_le k S.isTensor le_rfl h

/-- A modular full subcategory of a modular category has modular centralizer,
with both twists restricted from the given ribbon. -/
theorem modular_centralizer (r : RibbonStructure C) (hm : r.IsModular k)
    (hs : (r.pullback S.property.ι).IsModular k) :
    (r.pullback S.centralizer.property.ι).IsModular k := by
  let := BraidedFusionCategory.ofExisting k S.Category
  let := BraidedFusionCategory.ofExisting k S.centralizer.Category
  have nd := r.isMugerNondegenerate_of_isModular k hm
  have ns := (r.pullback S.property.ι).isMugerNondegenerate_of_isModular k hs
  apply ((r.pullback S.centralizer.property.ι).isModular_iff_trivialMuger k).mpr
  rw [S.centralizer.nondegenerate_iff_inf_centralizer, S.doubleCentralizerOver nd,
    inf_comm, ← S.nondegenerate_iff_inf_centralizer]
  exact ns

/-- Proper full replete fusion subcategories have strictly smaller rank. -/
theorem rank_lt_of_ne_top (h : S ≠ ⊤) :
    Nat.card (SimpleClass S.Category) < Nat.card (SimpleClass C) := by
  classical
  rw [Nat.card_congr S.simpleEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro sur
  apply h
  apply top_unique
  intro i _
  obtain ⟨j,rfl⟩ := sur i
  exact j.property

end CatLib.ClosedSimpleClasses
