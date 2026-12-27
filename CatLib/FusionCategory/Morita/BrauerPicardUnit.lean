/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:09:26 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardCoherence

/-! # The regular actions are the Brauer–Picard unitors -/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    (M : BrauerPicard k C)
local notation "𝒯" => transportFunctor k C
local notation "I" => regular k C

abbrev leftAction : Pairing (I) M M := M.val.regularLeftProduct
abbrev rightAction : Pairing M (I) M := M.val.regularRightProduct

private theorem regular_preserved :
    (I).property.translation.PreservedBy
      (FiniteSemisimpleBimoduleCategory.reindexTranslation (P := (I).val)
        (CentralTranslationComparison.regularIdentity C) (regularComparison k C))
      (BimoduleCategoryEquivalence.refl C C (I).val.carrier).functor :=
  (I).property.translation.changeIso_preservedBy (N := (I).val)
    (CentralTranslationComparison.regularIdentity C)
    (BimoduleCategoryEquivalence.refl C C (I).val.carrier)

@[simp] theorem ofProduct_leftAction : ofProduct (leftAction M) = (λ_ M).hom := by
  let J := BimoduleCategoryEquivalence.refl C C (I).val.carrier
  let K := BimoduleCategoryEquivalence.refl C C M.val.carrier
  let t := M.property.translation
  have h := ((realizes_multiplication (leftAction M)).leftUnit_iff M.property
    (regularComparison k C) (t.changeIso t K) J K regular_preserved
    (t.changeIso_preservedBy t K)).mp (BimoduleTensorProduct.IsProductMap.refl _)
  apply (𝒯).map_injective
  apply (cancel_epi (μ (𝒯) (I) M)).mp
  rw [map_ofProduct]
  apply (cancel_epi (ε (𝒯) ▷ (𝒯).obj M)).mp
  erw [← left_unitality (𝒯) M]
  apply hom_ext
  intro Z
  have a := h Z
  unfold K at a
  erw [CentralTranslationComparison.changeIso_refl] at a
  change _ ≫ 𝟙 _ = _ at a
  rw [Category.comp_id] at a
  change (transport M).map ((regularComparison k C).inv.app Z) ≫ _ = 𝟙 _
  erw [a,← Functor.map_comp,Iso.inv_hom_id_app,CategoryTheory.Functor.map_id]

@[simp] theorem ofProduct_rightAction : ofProduct (rightAction M) = (ρ_ M).hom := by
  let J := BimoduleCategoryEquivalence.refl C C (I).val.carrier
  let K := BimoduleCategoryEquivalence.refl C C M.val.carrier
  let t := M.property.translation
  have h := ((realizes_multiplication (rightAction M)).rightUnit_iff M.property
    (regularComparison k C) (t.changeIso t K) J K regular_preserved
    (t.changeIso_preservedBy t K)).mp (BimoduleTensorProduct.IsProductMap.refl _)
  apply (𝒯).map_injective
  apply (cancel_epi (μ (𝒯) M (I))).mp
  rw [map_ofProduct]
  apply (cancel_epi ((𝒯).obj M ◁ ε (𝒯))).mp
  erw [← right_unitality (𝒯) M]
  apply hom_ext
  intro Z
  have a := h Z
  unfold K at a
  erw [CentralTranslationComparison.changeIso_refl] at a
  change _ ≫ 𝟙 _ = _ at a
  rw [Category.comp_id] at a
  change (regularComparison k C).inv.app ((transport M).obj Z) ≫ _ = 𝟙 _
  erw [a,Iso.inv_hom_id_app]

end CatLib.BrauerPicard
