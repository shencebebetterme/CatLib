/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:59:59 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.MultifusionFaceIsos

/-! # The tensor differential of a tensorator gauge -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite DavydovYetter Words
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
local notation "D" x => ((unmop x)ᘁ : C)
variable (a : TwoCochain (𝟭 C)) (x y z : Cᴹᵒᵖ)
local notation "w" => (x,y,z,PUnit.unit)
local notation "i₃" => trimThree k (D x) (D y) (D z)

private theorem firstMergeTwo_value :
    innerEnd 2 0 (twoWord k a) (w) = inCoordinates ((i₃) ≪≫ (α_ _ _ _).symm)
      (a.atTensor ((D x) ⊗ (D y)) (D z)) := by
  let j := (CategoryTheory.Prod.fst C Cᴹᵒᵖ).mapIso (mergePair 1 0 (w))
  let e := whiskerRightIso (coefficientDualIso x y) (D z)
  have h := inCoordinates_of_natural (j ≪≫ trimTwo k (D (x ⊗ y)) (D z)) ((i₃) ≪≫ (α_ _ _ _).symm)
    e (a.atTensor _ _) (a.atTensor _ _)
    (by exact (Category.assoc _ _ _).trans (firstMergeTwo k x y z))
    (by simpa [e,MonoidalCategory.whiskerRightIso] using a.natural (coefficientDualIso x y).hom (𝟙 (D z)))
  change j.hom ≫ ((trimTwo k (D (x ⊗ y)) (D z)).hom ≫ a.atTensor _ _ ≫ (trimTwo k (D (x ⊗ y)) (D z)).inv) ≫ j.inv = _
  simpa only [inCoordinates,Iso.trans_hom,Iso.trans_inv,Category.assoc] using h

private theorem secondMergeTwo_value :
    innerEnd 2 1 (twoWord k a) (w) = inCoordinates (i₃) (a.atTensor (D x) ((D y) ⊗ (D z))) := by
  let j := (CategoryTheory.Prod.fst C Cᴹᵒᵖ).mapIso (mergePair 1 1 (w))
  let e := whiskerLeftIso (D x) (coefficientDualIso y z)
  have h := inCoordinates_of_natural (j ≪≫ trimTwo k (D x) (D (y ⊗ z))) (i₃)
    e (a.atTensor _ _) (a.atTensor _ _) (secondMergeTwo k x y z)
    (by simpa [e,MonoidalCategory.whiskerLeftIso] using a.natural (𝟙 (D x)) (coefficientDualIso y z).hom)
  change j.hom ≫ ((trimTwo k (D x) (D (y ⊗ z))).hom ≫ a.atTensor _ _ ≫ (trimTwo k (D x) (D (y ⊗ z))).inv) ≫ j.inv = _
  simpa only [inCoordinates,Iso.trans_hom,Iso.trans_inv,Category.assoc] using h

private theorem lastSplitTwo_value :
    lastEnd 2 (twoWord k a) (w) = inCoordinates ((i₃) ≪≫ (α_ _ _ _).symm) (a.atTensor (D x) (D y) ▷ (D z)) := by
  change lastEnd 2 (twoWord k a) (snoc 2 (x,y,PUnit.unit) z) = _
  rw [lastEnd_snoc]
  let i := (CategoryTheory.Prod.fst C Cᴹᵒᵖ).mapIso (splitPair 2 (x,y,PUnit.unit) z) ≪≫
    whiskerRightIso (trimTwo k (D x) (D y)) (D z)
  have he : i = (i₃) ≪≫ (α_ _ _ _).symm := Iso.ext (lastSplitTwo k x y z).symm
  rw [← he]
  simp only [i,twoWord,inCoordinates,Iso.trans_hom,Iso.trans_inv,whiskerRightIso,Functor.mapIso_hom,
    Functor.mapIso_inv,comp_whiskerRight,Category.assoc]
  rfl

/-- The tensor differential in degree two is precisely the infinitesimal
change of associator induced by a tensorator gauge. -/
theorem tensorBoundary_twoWord :
    tensorBoundary 2 (twoWord k a) = threeWord k (d₂ (𝟭 C) k a) := by
  funext t
  obtain ⟨x,y,z,⟨⟩⟩ := t
  simp only [tensorBoundary, Fin.sum_univ_two, Fin.val_zero, pow_zero,one_zsmul, Fin.val_one,pow_one,
    neg_one_zsmul,neg_sq,firstMergeTwo_value,secondMergeTwo_value,lastSplitTwo_value]
  simp only [threeWord, twoWord, d₂_identity,inCoordinates, Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,
    Iso.symm_inv,Preadditive.comp_sub,Preadditive.sub_comp,Preadditive.comp_add,Preadditive.add_comp,
    Category.assoc,Iso.inv_hom_id_assoc]
  simp only [whiskerLeft_comp,trimThree,whiskerLeftIso]
  dsimp only [wordPair,coefficientPair] at *
  simp only [sub_eq_add_neg,neg_add_rev,neg_neg]
  abel

end CatLib.InternalHochschild
