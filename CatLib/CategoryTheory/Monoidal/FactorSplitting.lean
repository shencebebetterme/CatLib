/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:13:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorTranslation

/-! # Splitting two successive factors in a comparison -/

@[expose] public section
noncomputable section
namespace CatLib.FactorSquare
open CategoryTheory MonoidalCategory Category
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z T U V W M L N A B D E F H K Q R S : C}
open FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {x : X ≅ A ⊗ U} {y : Y ≅ B ⊗ V} {c : A ⊗ K ≅ K ⊗ B}
    {q : U ≅ K ⊗ V} {f : X ≅ K ⊗ Y}

@[reassoc] theorem split_assoc (x : X ≅ A ⊗ U) (a : U ≅ K ⊗ V) (b : V ≅ L ⊗ W) :
    (split (split x a) b).hom ≫ (α_ A K L).hom ▷ W = (split x (split a b)).hom := by
  dsimp only [split,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom]
  monoidal

theorem split_left {x' : X ≅ B ⊗ U} (a : U ≅ K ⊗ V) (p : A ⟶ B)
    (h : x.hom ≫ p ▷ U = x'.hom) :
    (split x a).hom ≫ p ▷ K ▷ V = (split x' a).hom := by
  simp only [split,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,assoc]
  rw [← associator_inv_naturality_left,whisker_exchange_assoc,← assoc,h]

theorem split_right {a : U ≅ K ⊗ V} {b : U ≅ L ⊗ V} (x : X ≅ A ⊗ U) (p : K ⟶ L)
    (h : a.hom ≫ p ▷ V = b.hom) :
    (split x a).hom ≫ (A ◁ p) ▷ V = (split x b).hom := by
  simp only [split,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,assoc]
  rw [← associator_inv_naturality_middle,← whiskerLeft_comp_assoc,h]

theorem split_square (h : FactorSquare x y c q.hom f.hom) (d : V ≅ D ⊗ W) :
    (split x (split q d)).hom ≫ (pass c D).hom ▷ W = (split f (split y d)).hom := by
  unfold FactorSquare at h
  dsimp only [split,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom]
  calc
    _ = x.hom ≫ A ◁ q.hom ≫ A ◁ K ◁ d.hom ≫ (pass c (D ⊗ W)).hom ≫
        K ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv := by
      dsimp only [pass,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
        whiskerRightIso_hom,Iso.refl_hom]
      monoidal
    _ = _ := by
      rw [← reassoc_of% pass_natural c d.hom,← reassoc_of% h]
      simp only [whiskerLeft_comp,assoc]

theorem split_extend (h : FactorSquare x y c q.hom f.hom)
    (a : U ≅ M ⊗ T) (b : T ≅ L ⊗ W) (d : V ≅ D ⊗ W) (p : M ⊗ L ⟶ K ⊗ D)
    (e : (split a b).hom ≫ p ▷ W = (split q d).hom) :
    (split (split x a) b).hom ≫
      ((α_ A M L).hom ≫ A ◁ p ≫ (pass c D).hom) ▷ W = (split f (split y d)).hom := by
  rw [comp_whiskerRight,comp_whiskerRight,← assoc,split_assoc,← assoc,split_right x p e,
    split_square h d]

end CatLib.FactorSquare
