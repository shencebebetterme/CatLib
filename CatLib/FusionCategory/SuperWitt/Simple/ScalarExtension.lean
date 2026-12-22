/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:13:27 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.SymmetricClass
public import CatLib.FusionCategory.Witt.Cancellation

/-! # Scalar extension of anisotropic categories without invertible simples
other than the unit

A proper condensation in X ⊠ sVec would leave a module category equivalent
to X while still containing the odd line as a nontrivial invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
open Functor.LaxMonoidal
attribute [local instance] centerRigid
set_option synthInstance.maxSize 4096
variable (X : Witt.Model ℂ)

variable (Y : Model ℂ) (j : LinearBraidedEmbedding ℂ X.C Y.C)

def reverseInclusion :
    LinearBraidedEmbedding ℂ X.reverse.C Y.reverse.C := by
  let F := j.F
  have w (V W : X.C) : μ F V W ≫ F.map (β_ W V).inv =
      (β_ (F.obj W) (F.obj V)).inv ≫ μ F W V := by
    apply (cancel_mono (F.map (β_ W V).hom)).mp
    rw [Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
      Category.assoc, Functor.LaxBraided.braided, Iso.inv_hom_id_assoc]
  let m : F.Monoidal := inferInstanceAs j.F.Monoidal
  exact { F := F, ff := j.ff, braided := { m with braided := w }, additive := j.additive,
          linear := j.linear }

def reverseExtension (test : ∀ W, Y.base.F.essImage W ↔ ∀ V, Centralizes (j.F.obj V) W)
    (e : LinearBraidedEquivalence ℂ X.C X.reverse.C) :
    LinearBraidedEquivalence ℂ Y.C Y.reverse.C := by
  apply (baseChangeEquivalence (X:=X) (Z:=Y) j test).symm.trans
  apply (baseChangeCongr (X:=X) (Y:=X.reverse) e).trans
  apply baseChangeEquivalence (X:=X.reverse) (Z:=Y.reverse) (reverseInclusion X Y j)
  intro W
  exact (test W).trans (forall_congr' fun V =>
    (centralizes_reverse_iff (j.F.obj V) W).symm)

private theorem no_over (no : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    {D : Type 1} [Category.{0} D] [FusionCategory ℂ D] (d : Over ℂ D)
    (F : X.C ⥤ D) [F.Monoidal] [F.IsEquivalence] : False := by
  let H := d.j.F ⋙ Center.forget D
  let L := SVec.oddLine ℂ
  let V := F.objPreimage (H.obj L)
  let t : F.obj V ≅ H.obj L := F.objObjPreimageIso _
  have i := (isTensorInvertible_map_iff F V).mp
    (((SVec.oddLine_invertible ℂ).map H).of_iso t.symm)
  obtain ⟨u⟩ := no V i
  exact SVec.oddLine_not_unit ℂ ⟨d.faithfulUnderlying.preimageIso
    (t.symm ≪≫ F.mapIso u ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso H)⟩

theorem extension_anisotropic_of (Y : Model ℂ) (j₀ : LinearBraidedEmbedding ℂ X.reverse.C Y.reverse.C)
    (dim : fusionGlobalFPDim (C:=Y.C) ℂ = fusionGlobalFPDim (C:=X.C) ℂ * 2)
    (an : IsCompletelyAnisotropic ℂ X.C)
    (no : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C)) :
    IsCompletelyAnisotropic ℂ Y.C := by
  intro A m h
  by_contra ne
  let := h.1.1
  let := RightModules.rigid ℂ A h.1.2
  let := RightModules.fusion ℂ A h
  let := SimpleClass.fintype ℂ X.C
  let := SimpleClass.fintype ℂ Y.C
  let := SimpleClass.fintype ℂ (RightModules A)
  let j := j₀.trans (centralInduction Y A h)
  let F : X.C ⥤ RightModules A := j.F ⋙ Center.forget (RightModules A)
  let ff := TensorFunctor.fullyFaithfulOfAnisotropic ℂ j.F an.reverse
  have d := two_le_fusionFPDim_of_nontrivial_algebra ℂ A h.not_isZero ne
  have e : fusionGlobalFPDim (C:=X.C) ℂ = fusionGlobalFPDim (C:=RightModules A) ℂ := by
    apply le_antisymm (FusionImage.globalFPDim_le (k:=ℂ) F ff)
    rw [RightModules.globalFPDim ℂ A h,dim]
    apply (div_le_iff₀ (by linarith : 0 < fusionFPDim ℂ A)).mpr
    exact mul_le_mul_of_nonneg_left d (zero_le_one.trans (one_le_fusionGlobalFPDim ℂ X.C))
  let := FusionImage.isEquivalence_of_globalFPDim ℂ F ff e
  exact no_over X no (modulesOver Y A h) F

theorem split_extension (test : ∀ W, Y.base.F.essImage W ↔ ∀ V, Centralizes (j.F.obj V) W)
    (dim : fusionGlobalFPDim (C:=Y.C) ℂ = fusionGlobalFPDim (C:=X.C) ℂ * 2)
    (an : IsCompletelyAnisotropic ℂ X.C)
    (no : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    (e : LinearBraidedEquivalence ℂ X.C X.reverse.C) :
    baseChange ℂ (Witt.classOf X) ∈ pointedImage ⊔ orderTwo := by
  rw [baseChange_eq_of_centralizer (X:=X) (Z:=Y) j test]
  exact self_reverse_class _ (extension_anisotropic_of X Y (reverseInclusion X Y j) dim an no)
    (reverseExtension X Y j test e)

theorem trivial_pointed_part (an : IsCompletelyAnisotropic ℂ X.C)
    (no : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    (e : LinearBraidedEquivalence ℂ X.C X.reverse.C) :
    baseChange ℂ (Witt.classOf X) ∈ pointedImage ⊔ orderTwo := by
  exact split_extension X X.tensorSVec X.tensorSVecInclusion X.tensorSVec_test
    X.tensorSVec_fpDim an no e

end CatLib.SuperWitt
