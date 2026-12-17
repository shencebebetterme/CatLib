/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:12:15 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.ThirdRootObstruction
public import CatLib.FusionCategory.Pointed.CategoricalDimension
public import CatLib.FusionCategory.FusionMultiplicity.TensorComparison
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # The local hypothesis in EGNO 9.16.1

The split pointed category over 𝔽₇ with carry associator has dimension
three, but admits no pointed integral model over ℤ₍₇₎. The fraction
field is ℚ. In particular the base is neither Henselian nor complete.
-/

@[expose] public section
noncomputable section
namespace CatLib.LiftingExample
open CategoryTheory MonoidalCategory IsLocalRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem fraction_field : letI := inclusion.toAlgebra
    IsFractionRing Base ℚ := by
  let := inclusion.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := Base) (A := ℚ) fun x => by simp
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization prime.primeCompl Base ℚ

abbrev CategoryModel := TwistedGradedVec carry carry_cocycle

theorem split : IsSplit Residue CategoryModel := GradedVec.isSplit _ C₃

def doubleDualIso (i : SimpleClass CategoryModel) :
    i.rep ≅ (doubleDual CategoryModel).obj i.rep :=
  let h := TwistedGradedVec.pointed carry carry_cocycle i.rep inferInstance
  (h.dual (i.repᘁ : CategoryModel)).dualIso i.rep ((i.repᘁ : CategoryModel)ᘁ : CategoryModel)

theorem dimension (s : ∀ i : SimpleClass CategoryModel,
    i.rep ≅ (doubleDual CategoryModel).obj i.rep) :
    categoricalDimOfIso Residue s = 3 := by
  rw [categoricalDimOfIso_of_pointed (TwistedGradedVec.pointed carry carry_cocycle),
    ← Nat.card_congr (TwistedGradedVec.gradingGroupEquiv carry carry_cocycle).toEquiv,
    Nat.card_eq_fintype_card,group_card]
  simp

theorem dimension_ne_zero : categoricalDimOfIso Residue doubleDualIso ≠ 0 := by
  rw [dimension]
  decide

theorem not_henselian : ¬ HenselianRing Base (maximalIdeal Base) := by
  intro h
  obtain ⟨B,hB⟩ := special.exists_lift reduction reduction_surjective (by rw [group_card]; decide)
  apply no_cocycle_lift _ B.pentagon
  refine ⟨fun _ _ => 1,fun a b c => ?_⟩
  have eq := congrArg (fun D : PointedForm Residue C₃ => D.associator a b c) hB
  simp only [associatorCoboundary,mul_one,div_one]
  exact eq.symm

theorem not_complete : ¬ IsAdicComplete (maximalIdeal Base) Base := by
  intro h
  exact not_henselian inferInstance

end CatLib.LiftingExample
