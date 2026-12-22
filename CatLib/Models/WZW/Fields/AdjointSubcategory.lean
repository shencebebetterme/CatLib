/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:25:30 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Trichotomy
public import CatLib.FusionCategory.Grading.TambaraYamagamiSplitting
public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification
public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionCategory.Grading.MaximalSymmetric

/-! # Nonpointed WZW fusion subcategories contain the adjoint category -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType ClosedSimpleClasses
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {t : DynkinType} {k : ℕ}
local notation "M" => quantumModel t k
local notation "Sub" => ClosedSimpleClasses ℂ (W t k)

theorem mult_labels (a b c : Weight t k) :
    fusionMultiplicity ℂ ((M).labels a).rep ((M).labels b).rep ((M).labels c).rep = mult a b c :=
  fusionMultiplicity_congr ℂ ((M).repIso a) ((M).repIso b) ((M).repIso c)

theorem labels_closed (S : Sub) : FusionClosed (fun a => S.mem ((M).labels a)) where
  vacuum := by rw [quantumModel_labels_vacuum]; exact S.unit
  dual := by
    intro a h
    rw [quantumModel_labels_charge]
    exact S.dual _ h
  mul := by
    intro a b c u ha hb
    exact S.mul _ _ _ ha hb (by rwa [mult_labels])

variable [Fintype (SimpleClass (W t k))]

/-- Lemma 4.2 for full replete fusion subcategories of the quantum model. -/
theorem adjoint_le (hk : 1 ≤ k) (u : k ≠ 2) (S : Sub)
    (np : ¬ IsPointedTensorCategory (C := S.Category)) :
    (⊤ : Sub).adjoint ≤ S := by
  have e : ∃ a, S.mem ((M).labels a) ∧ a.qdim ≠ 1 := by
    by_contra! h
    apply np
    apply S.pointed_iff_le_invertibles.mpr
    intro i hi
    obtain ⟨a,rfl⟩ := (M).labels.surjective i
    change IsTensorInvertible _
    rw [simple_invertible_iff_fpDim_sq_one ℂ,quantumModel_fpDim,h a hi,one_pow]
  obtain ⟨a,ha,p⟩ := e
  have d := adjoint_support hk u p _ (labels_closed S) ha
  apply (property_le_iff ..).mp
  rw [property_adjoint]
  let B := fusionBasedRingData (C := W t k) ℂ
  let U := (⊤ : Sub)
  let K := ClosedSimpleClasses.generated ℂ {i | ∃ j, U.mem j ∧ B.coeff j (B.dual j) i ≠ 0}
  have eq : adjointSubcategory U.property = K.property := adjointSubcategory_support ℂ U.mem
  rw [eq]
  apply (property_le_iff ..).mpr
  intro i h
  apply (S.simple_rep _).mp
  apply S.isTensor.of_generated ℂ _ h
  rintro z ⟨j,_,m⟩
  apply (S.simple_rep _).mpr
  obtain ⟨x,rfl⟩ := (M).labels.surjective j
  obtain ⟨y,rfl⟩ := (M).labels.surjective z
  change (fusionClassBasis ℂ).repr (fusionClassBasis ℂ ((M).labels x) *
    fusionClassBasis ℂ (fusionDualClass ℂ ((M).labels x))) ((M).labels y) ≠ 0 at m
  rw [fusionClassBasis_mul_coeff,Nat.cast_ne_zero,← quantumModel_labels_charge t k x,
    mult_labels,mult_comm,mult_diagonal] at m
  exact d x y m

end CatLib.WZW
