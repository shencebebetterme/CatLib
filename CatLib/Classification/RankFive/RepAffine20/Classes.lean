/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:00:01 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.SymmetricRecognition
public import CatLib.Models.RankFive.CenterlessAffine

/-! # Braided and ribbon categories with the fusion table of the degree-five affine group -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepAffine20
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

local notation "R" => IntegralRule.repAffine20

theorem support : (R).table.DiagonalSupport := (R).diagonal (by decide) (by decide)

theorem recognized : (R).Recognized := by
  intro G g fin order z c
  exact affine20_of_centerless order z

section

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)
include h

/-- The unique nonlinear simple has dimension four. Its squared dimension
is strictly greater than three quarters of the global dimension. -/
theorem symmetric : ∀ X Y : C, Centralizes X Y := by
  have near := (R).laws.nearIntegralAt e h 4 (by decide) (by decide +kernel)
  have weak : IsWeaklyIntegralFusion (C := C) ℂ :=
    ⟨(R).order, by rw [Int.cast_natCast, (R).total h]⟩
  apply near.symmetric_of_three_quarters weak
  rw [(R).total h, (R).dimension h]
  norm_num [IntegralRule.degrees, IntegralRule.order]

theorem braided_normal_form :
    Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ (R).group)) :=
  (R).ordinary h support (symmetric h) recognized

end

theorem models : BraidedModels (R).symmetricModel :=
  (R).symmetric_models support (fun P => symmetric P.table_eq) recognized

def braidedClasses :
    Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repAffine20)) ≃ Unit :=
  models.braidedClasses

def ribbonClasses :
    Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repAffine20)) ≃ Unit :=
  models.ribbonClasses support

theorem card_braided :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repAffine20))) = 1 :=
  models.card_braided.trans (by simp)

theorem card_ribbon :
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repAffine20))) = 1 :=
  (models.card_ribbon support).trans (by simp)

theorem forgetRibbon_bijective :
    Function.Bijective (RibbonRealization.forgetRibbon.{1,0} ℂ (table_laws .repAffine20)) :=
  models.forget_bijective support

end CatLib.RankFive.RepAffine20
