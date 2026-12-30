/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:02:17 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.SymmetricRecognition
public import CatLib.Classification.BraidedModelResize
public import CatLib.Models.RankFive.CenterlessAffine
public import CatLib.FusionCategory.Braid.ConstantTwist

/-! # Braided and ribbon categories with the fusion table of the group of order 21 with trivial center -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepFrobenius21
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

local notation "R" => IntegralRule.repFrobenius21

theorem support : (R).table.DiagonalSupport := (R).diagonal (by decide) (by decide)

theorem recognized : (R).Recognized := by
  intro G g fin order z c
  exact frobenius21_of_centerless order z

section

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)
include h

/-- The square of a degree-three simple is supported on a dual pair,
while its adjoint product has full support. -/
theorem symmetric : ∀ X Y : C, Centralizes X Y := by
  obtain ⟨r, _⟩ := (R).exists_positive h
  have dual : e 4 = fusionDualClass ℂ (e 3) := ((R).laws.simple_labels ℂ e h).2 3
  have scalar : HasScalarDoubleBraiding ℂ (e 3).rep (e 3).rep := by
    apply hasScalarDoubleBraiding_of_constant_twist r.toBraidingTwist (Vafa.twistUnit ℂ r (e 3))
    intro z occ
    obtain ⟨j,rfl⟩ := e.surjective z
    change categoryTable ℂ e 3 3 j ≠ 0 at occ
    rw [h] at occ
    have pair : ∀ i, (R).table 3 3 i ≠ 0 → i = 3 ∨ i = 4 := by decide
    rcases pair j occ with rfl | rfl
    · rfl
    · rw [dual]
      exact Vafa.twistUnit_dual ℂ r (e 3)
  have full : ∀ z : SimpleClass C,
      fusionMultiplicity ℂ (e 3).rep (fusionDualClass ℂ (e 3)).rep z.rep ≠ 0 := by
    intro z
    obtain ⟨j,rfl⟩ := e.surjective z
    rw [← dual]
    change categoryTable ℂ e 3 4 j ≠ 0
    rw [h]
    exact (by decide : ∀ i, (R).table 3 4 i ≠ 0) j
  exact symmetric_of_transparent_full_adjoint (fun z => centralizes_adjoint_entry scalar (full z)) full

theorem braided_normal_form :
    Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ (R).group)) :=
  (R).ordinary h support (symmetric h) recognized

end

theorem models : BraidedModels (R).symmetricModel :=
  (R).symmetric_models support (fun P => symmetric P.table_eq) recognized

universe u v

def braidedClasses :
    Quotient (BraidedRealization.braidedSetoid.{u,v} ℂ (table_laws .repFrobenius21)) ≃ Unit :=
  (BraidedModels.resize.{u,v} models).braidedClasses

def ribbonClasses :
    Quotient (RibbonRealization.ribbonSetoid.{u,v} ℂ (table_laws .repFrobenius21)) ≃ Unit :=
  (BraidedModels.resize.{u,v} models).ribbonClasses support

theorem card_braided :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{u,v} ℂ (table_laws .repFrobenius21))) = 1 :=
  (BraidedModels.resize.{u,v} models).card_braided.trans (by simp)

theorem card_ribbon :
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{u,v} ℂ (table_laws .repFrobenius21))) = 1 :=
  ((BraidedModels.resize.{u,v} models).card_ribbon support).trans (by simp)

theorem forgetRibbon_bijective :
    Function.Bijective (RibbonRealization.forgetRibbon.{u,v} ℂ (table_laws .repFrobenius21)) :=
  (BraidedModels.resize.{u,v} models).forget_bijective support

end CatLib.RankFive.RepFrobenius21
