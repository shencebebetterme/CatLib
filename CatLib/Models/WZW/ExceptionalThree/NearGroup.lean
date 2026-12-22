/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:20:43 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Induction
public import CatLib.FusionCategory.NearIntegral.Complement
public import CatLib.FusionCategory.Pointed.UnitCount
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The single noninvertible simple of the G₂ extension -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open scoped Classical
open MonoidalLinear Category
set_option synthInstance.maxSize 4096
attribute [local instance] comm ixFusion localFusion ixRigid localRigid X_simple
open Finset

def exceptional : SimpleClass IX := .of X

theorem exceptional_dim : fusionFPDim ℂ exceptional.rep = δ :=
  (fusionFPDim_iso ℂ (SimpleClass.repOfIso X)).trans X_dim

abbrev inclusion : Local ⥤ IX := (IsLocalModule A₁.X).ι

theorem complement :
    IsNearIntegralAt ℂ exceptional ∧
    (∀ i : SimpleClass IX, IsTensorInvertible i.rep ↔ i ≠ exceptional) ∧
    (∀ i : SimpleClass IX, inclusion.essImage i.rep ↔ i ≠ exceptional) := by
  let _ := SimpleClass.fintype ℂ IX
  let _ := SimpleClass.fintype ℂ Local
  apply FusionImage.nearGroup inclusion (Functor.FullyFaithful.ofFullyFaithful inclusion)
    local_pointed
  · rw [exceptional_dim]
    unfold δ
    linarith [Real.sqrt_nonneg 21]
  · rw [exceptional_dim,local_dim,ix_dim]

theorem kappa : fusionMultiplicity ℂ exceptional.rep exceptional.rep exceptional.rep = 3 := by
  let _ := SimpleClass.fintype ℂ IX
  have a := ix_dim
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass IX)),
    ← sum_erase_add _ _ (mem_univ exceptional)] at a
  simp only [Equiv.refl_apply,exceptional_dim] at a
  have h := complement.1.quadratic
  rw [exceptional_dim] at h
  have e : (fusionMultiplicity ℂ exceptional.rep exceptional.rep exceptional.rep : ℝ) = 3 := by
    apply mul_right_cancel₀ (show δ ≠ 0 by unfold δ; positivity)
    linarith [quadratic]
  exact_mod_cast e

abbrev Z₃ := Multiplicative (ZMod 3)

def cyclic : Z₃ ≃* (Skeleton Local)ˣ := by
  have h := (pointed_iff_card_units ℂ).mp local_pointed
  rw [local_dim] at h
  have n : Nat.card (Skeleton Local)ˣ = 3 := by exact_mod_cast h
  exact (mulEquivOfPrimeCardEq n (by simp [Z₃,Nat.card_eq_fintype_card,ZMod.card])).symm

def localLabels : Z₃ ≃ SimpleClass Local :=
  let _ := FusionCategory.simpleUnit (C:=Local) ℂ
  cyclic.toEquiv.trans (simpleClassEquivTensorUnits local_pointed).symm

theorem local_val (a : Z₃) : toSkeleton (localLabels a).rep = (cyclic a).val := by
  let _ := FusionCategory.simpleUnit (C:=Local) ℂ
  rw [← simpleClassEquivTensorUnits_val local_pointed]
  simp [localLabels]

def image (a : Z₃) : SimpleClass IX :=
  let _ := FusionImage.simple ℂ inclusion (Functor.FullyFaithful.ofFullyFaithful inclusion)
    (localLabels a).rep
  SimpleClass.of (inclusion.obj (localLabels a).rep)

def imageIso (a : Z₃) : (image a).rep ≅ inclusion.obj (localLabels a).rep :=
  let _ := FusionImage.simple ℂ inclusion (Functor.FullyFaithful.ofFullyFaithful inclusion)
    (localLabels a).rep
  SimpleClass.repOfIso _

theorem image_injective : Function.Injective image := by
  intro a b h
  let e := (imageIso a).symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫ imageIso b
  apply localLabels.injective
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨inclusion.preimageIso e⟩

theorem image_mul (a b : Z₃) : Nonempty ((image a).rep ⊗ (image b).rep ≅ (image (a*b)).rep) := by
  have e : Nonempty ((localLabels a).rep ⊗ (localLabels b).rep ≅ (localLabels (a*b)).rep) := by
    apply toSkeleton_eq_toSkeleton_iff.mp
    rw [Skeleton.toSkeleton_tensorObj,local_val,local_val,local_val,map_mul,Units.val_mul]
  exact ⟨(imageIso a ⊗ᵢ imageIso b) ≪≫ Functor.Monoidal.μIso inclusion _ _ ≪≫
    inclusion.mapIso e.some ≪≫ (imageIso _).symm⟩

theorem image_ne (a) : image a ≠ exceptional :=
  (complement.2.2 _).mp ⟨_,⟨(imageIso a).symm⟩⟩

theorem cover (i : SimpleClass IX) (h : i ≠ exceptional) : ∃ a, image a = i := by
  obtain ⟨Y,⟨e⟩⟩ := (complement.2.2 i).mpr h
  let _ : Simple (inclusion.obj Y) := Simple.of_iso e
  let l := LinearEquiv.ofBijective (inclusion.mapLinearMap ℂ (X:=Y) (Y:=Y))
    ((Functor.FullyFaithful.ofFullyFaithful inclusion).map_bijective Y Y)
  let _ := (IsMultifusionCategory.semisimple (k:=ℂ) Y).simple_of_end_finrank_one ℂ
    (l.finrank_eq.trans (finrank_endomorphism_simple_eq_one ℂ (inclusion.obj Y)))
  obtain ⟨a,t⟩ := localLabels.surjective (.of Y)
  have v := eqToIso (congrArg SimpleClass.rep t) ≪≫ SimpleClass.repOfIso Y
  let b := imageIso a ≪≫ inclusion.mapIso v ≪≫ e
  exact ⟨a,by simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨b⟩⟩

theorem image_one : image 1 = fusionUnitClass ℂ := by
  have e : Nonempty ((localLabels 1).rep ≅ 𝟙_ Local) := by
    apply toSkeleton_eq_toSkeleton_iff.mp
    rw [local_val,map_one,Units.val_one,Skeleton.one_eq]
  let b := imageIso 1 ≪≫ inclusion.mapIso e.some ≪≫
    (Functor.Monoidal.εIso inclusion).symm ≪≫ (fusionUnitClassRepIso ℂ).symm
  simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨b⟩

end CatLib.WZW.ExceptionalThree
