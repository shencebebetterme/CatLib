/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:16:35 +08:00
-/
module

public import CatLib.FusionCategory.MugerRibbonSplitting
public import CatLib.FusionCategory.ClosedSimpleRibbon
import CatLib.TensorCategory.CentralizerModular.Properties
import CatLib.TensorCategory.Ribbon.RibbonStructures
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
section
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

omit [Fintype (SimpleClass C)] in
/-- Restricting the twist or pulling back the ribbon gives the same structure. -/
theorem restrictRibbon_eq_pullback (r : RibbonStructure C) :
    S.restrictRibbon r = r.pullback S.property.ι := by
  apply RibbonStructure.ext_twist
  ext X
  exact (r.map_pullback S.property.ι X).symm

/-- A modular full subcategory of a modular category has modular centralizer,
with both twists restricted from the given ribbon. -/
theorem modular_centralizer (r : RibbonStructure C) (hm : r.IsModular k)
    (hs : (r.pullback S.property.ι).IsModular k) :
    (r.pullback S.centralizer.property.ι).IsModular k := by
  rw [← restrictRibbon_eq_pullback, ← isModularSubcategory_iff] at hs ⊢
  rw [centralizer, centralizerClasses_property]
  exact TensorCategory.IsModularSubcategory.centralizer k r.θ hm
    (fun X _ => split_of_isAlgClosed C k X) S.property hs

omit [IsAlgClosed k] in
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

/-- The centralizer of a nontrivial nondegenerate subcategory is proper. -/
theorem centralizer_ne_top (nd : IsMugerNondegenerate S.Category)
    (h : S ≠ trivial k) : S.centralizer ≠ ⊤ := by
  intro eq
  apply h
  simpa only [eq, inf_top_eq] using S.nondegenerate_iff_inf_centralizer.mp nd

end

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

end CatLib.ClosedSimpleClasses
