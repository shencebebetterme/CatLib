/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:00:53 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.MultifusionFaceIsos

/-! # The five faces of the linearized pentagon -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite DavydovYetter Words
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
local notation "D" x => ((unmop x)ᘁ : C)
variable (c : AssociatorCochain C) (x y z v : Cᴹᵒᵖ)
local notation "w" => (x,y,z,v,PUnit.unit)
local notation "i₄" => trimFour k (D x) (D y) (D z) (D v)

/-- Endomorphism coordinates on the right-associated product of three variables. -/
abbrev rightEnd (c : AssociatorCochain C) (X Y Z : C) : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) :=
  (α_ X Y Z).inv ≫ c.atTriple X Y Z

private theorem rightEnd_natural {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ rightEnd k c X' Y' Z' = rightEnd k c X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  simp only [rightEnd,Category.assoc,associator_inv_naturality_assoc,c.natural]

private theorem firstMergeThree_value :
    innerEnd 3 0 (threeWord k c) (w) = inCoordinates ((i₄) ≪≫ (α_ _ _ _).symm) (rightEnd k c ((D x) ⊗ (D y)) (D z) (D v)) := by
  let j := (CategoryTheory.Prod.fst C Cᴹᵒᵖ).mapIso (mergePair 2 0 (w))
  let e := whiskerRightIso (coefficientDualIso x y) ((D z) ⊗ (D v))
  have h := inCoordinates_of_natural (j ≪≫ trimThree k (D (x ⊗ y)) (D z) (D v)) ((i₄) ≪≫ (α_ _ _ _).symm)
    e (rightEnd k c _ _ _) (rightEnd k c _ _ _) (by exact (Category.assoc _ _ _).trans (firstMergeThree k x y z v))
    (by simpa [e,MonoidalCategory.whiskerLeftIso,MonoidalCategory.whiskerRightIso] using rightEnd_natural k c (coefficientDualIso x y).hom (𝟙 (D z)) (𝟙 (D v)))
  change j.hom ≫ ((trimThree k (D (x ⊗ y)) (D z) (D v)).hom ≫ (α_ _ _ _).inv ≫ c.atTriple _ _ _ ≫ (trimThree k (D (x ⊗ y)) (D z) (D v)).inv) ≫ j.inv = _
  simpa only [inCoordinates,rightEnd,Iso.trans_hom,Iso.trans_inv,Category.assoc] using h

private theorem secondMergeThree_value :
    innerEnd 3 1 (threeWord k c) (w) = inCoordinates ((i₄) ≪≫ whiskerLeftIso (D x) (α_ _ _ _).symm) (rightEnd k c (D x) ((D y) ⊗ (D z)) (D v)) := by
  let j := (CategoryTheory.Prod.fst C Cᴹᵒᵖ).mapIso (mergePair 2 1 (w))
  let e := whiskerLeftIso (D x) (whiskerRightIso (coefficientDualIso y z) (D v))
  have h := inCoordinates_of_natural (j ≪≫ trimThree k (D x) (D (y ⊗ z)) (D v)) ((i₄) ≪≫ whiskerLeftIso (D x) (α_ _ _ _).symm)
    e (rightEnd k c _ _ _) (rightEnd k c _ _ _) (by exact (Category.assoc _ _ _).trans (secondMergeThree k x y z v))
    (by simpa [e,MonoidalCategory.whiskerLeftIso,MonoidalCategory.whiskerRightIso] using rightEnd_natural k c (𝟙 (D x)) (coefficientDualIso y z).hom (𝟙 (D v)))
  change j.hom ≫ ((trimThree k (D x) (D (y ⊗ z)) (D v)).hom ≫ (α_ _ _ _).inv ≫ c.atTriple _ _ _ ≫ (trimThree k (D x) (D (y ⊗ z)) (D v)).inv) ≫ j.inv = _
  simpa only [inCoordinates,rightEnd,Iso.trans_hom,Iso.trans_inv,Category.assoc] using h

private theorem thirdMergeThree_value :
    innerEnd 3 2 (threeWord k c) (w) = inCoordinates (i₄) (rightEnd k c (D x) (D y) ((D z) ⊗ (D v))) := by
  let j := (CategoryTheory.Prod.fst C Cᴹᵒᵖ).mapIso (mergePair 2 2 (w))
  let e := whiskerLeftIso (D x) (whiskerLeftIso (D y) (coefficientDualIso z v))
  have h := inCoordinates_of_natural (j ≪≫ trimThree k (D x) (D y) (D (z ⊗ v))) (i₄)
    e (rightEnd k c _ _ _) (rightEnd k c _ _ _) (thirdMergeThree k x y z v)
    (by simpa [e,MonoidalCategory.whiskerLeftIso,MonoidalCategory.whiskerRightIso] using rightEnd_natural k c (𝟙 (D x)) (𝟙 (D y)) (coefficientDualIso z v).hom)
  change j.hom ≫ ((trimThree k (D x) (D y) (D (z ⊗ v))).hom ≫ (α_ _ _ _).inv ≫ c.atTriple _ _ _ ≫ (trimThree k (D x) (D y) (D (z ⊗ v))).inv) ≫ j.inv = _
  simpa only [inCoordinates,rightEnd,Iso.trans_hom,Iso.trans_inv,Category.assoc] using h

private theorem lastSplitThree_value :
    lastEnd 3 (threeWord k c) (w) =
      inCoordinates ((i₄) ≪≫ whiskerLeftIso (D x) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)
        (rightEnd k c (D x) (D y) (D z) ▷ (D v)) := by
  change lastEnd 3 (threeWord k c) (snoc 3 (x,y,z,PUnit.unit) v) = _
  rw [lastEnd_snoc]
  let i := (CategoryTheory.Prod.fst C Cᴹᵒᵖ).mapIso (splitPair 3 (x,y,z,PUnit.unit) v) ≪≫
    whiskerRightIso (trimThree k (D x) (D y) (D z)) (D v)
  have he : i = (i₄) ≪≫ whiskerLeftIso (D x) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm :=
    Iso.ext (lastSplitThree k x y z v).symm
  rw [← he]
  simp only [i,threeWord,rightEnd,inCoordinates,Iso.trans_hom,Iso.trans_inv,whiskerRightIso,Functor.mapIso_hom,
    Functor.mapIso_inv,comp_whiskerRight,Category.assoc]
  rfl

/-- The closed-pentagon equation in right-associated endomorphism coordinates. -/
private theorem closedPentagon (hc : d₃ C k c = 0) (W X Y Z : C) :
    inCoordinates (whiskerLeftIso W (α_ X Y Z).symm ≪≫ (α_ W (X ⊗ Y) Z).symm)
        (rightEnd k c W X Y ▷ Z) +
      inCoordinates (whiskerLeftIso W (α_ X Y Z).symm) (rightEnd k c W (X ⊗ Y) Z) +
      W ◁ rightEnd k c X Y Z =
    inCoordinates (α_ W X (Y ⊗ Z)).symm (rightEnd k c (W ⊗ X) Y Z) +
      rightEnd k c W X (Y ⊗ Z) := by
  let l := whiskerRightIso (α_ W X Y) Z ≪≫ (α_ W (X ⊗ Y) Z) ≪≫ whiskerLeftIso W (α_ X Y Z)
  let s := (α_ (W ⊗ X) Y Z) ≪≫ (α_ W X (Y ⊗ Z))
  have e : l = s := Iso.ext (pentagon W X Y Z)
  have h := congrFun (congrFun (congrFun (congrFun hc W) X) Y) Z
  simp only [d₃,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,sub_eq_zero] at h
  have g : l.inv ≫ _ = s.inv ≫ _ := (congrArg (l.inv ≫ ·) h).trans (by rw [e])
  simpa only [l,s,inCoordinates,rightEnd,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,
    whiskerLeftIso,whiskerRightIso,Preadditive.comp_add,whiskerLeft_comp,comp_whiskerRight,
    Category.assoc,inv_hom_whiskerRight_assoc,Iso.inv_hom_id_assoc] using g

/-- A solution of the linearized pentagon is a cocycle for the ordinary tensor differential. -/
theorem tensorBoundary_threeWord (hc : d₃ C k c = 0) :
    tensorBoundary 3 (threeWord k c) = 0 := by
  funext t
  obtain ⟨x,y,z,v,⟨⟩⟩ := t
  have h := closedPentagon k c hc (D x) (D y) (D z) (D v)
  have e := congrArg (inCoordinates (trimFour k (D x) (D y) (D z) (D v))) h
  simp only [tensorBoundary,Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,one_zsmul,
    pow_one,neg_one_zsmul,neg_sq,firstMergeThree_value,secondMergeThree_value,thirdMergeThree_value,
    lastSplitThree_value,Pi.zero_apply]
  simp only [threeWord,inCoordinates,rightEnd,Iso.trans_hom,Iso.trans_inv,trimFour,whiskerLeftIso,
    Iso.symm_hom,Iso.symm_inv,Preadditive.comp_add,Preadditive.add_comp,whiskerLeft_comp,Category.assoc] at e ⊢
  dsimp only [wordPair,coefficientPair] at *
  norm_num only [Int.reducePow,Int.reduceNeg,neg_one_zsmul,one_zsmul]
  rw [← sub_eq_zero] at e
  convert e using 1
  abel

end CatLib.InternalHochschild
