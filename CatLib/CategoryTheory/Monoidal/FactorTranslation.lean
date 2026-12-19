/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:09:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorSquare
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Translating a factorization by a tensor functor and a fixed right factor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z T U V W M L N A B D E F H K Q R S : C}
open FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- A functor commuting with the left action, twisted by F. -/
structure FactorTranslation {F : C ⥤ C} (c : F.CoreMonoidal) where
  run : C ⥤ C
  δ (X Y : C) : run.obj (X ⊗ Y) ≅ F.obj X ⊗ run.obj Y
  natL {X Y : C} (f : X ⟶ Y) (Z : C) :
    run.map (f ▷ Z) ≫ (δ Y Z).hom = (δ X Z).hom ≫ F.map f ▷ run.obj Z
  natR (X : C) {Y Z : C} (f : Y ⟶ Z) :
    run.map (X ◁ f) ≫ (δ X Z).hom = (δ X Y).hom ≫ F.obj X ◁ run.map f
  assocMap (X Y Z : C) :
    (δ (X ⊗ Y) Z).hom ≫ (c.μIso X Y).inv ▷ run.obj Z ≫ (α_ _ _ _).hom =
      run.map (α_ X Y Z).hom ≫ (δ X (Y ⊗ Z)).hom ≫ F.obj X ◁ (δ Y Z).hom

namespace FactorTranslation
variable {J : C ⥤ C} (c : J.CoreMonoidal)

def right (L : C) : FactorTranslation c where
  run := J ⋙ tensorRight L
  δ X Y := whiskerRightIso (c.μIso X Y).symm L ≪≫ α_ _ _ _
  natL {X Y} f Z := by
    let := c.toMonoidal
    change J.map (f ▷ Z) ▷ L ≫ (c.μIso Y Z).inv ▷ L ≫ (α_ _ _ _).hom =
      ((c.μIso X Z).inv ▷ L ≫ (α_ _ _ _).hom) ≫ J.map f ▷ (J.obj Z ⊗ L)
    have h : (c.μIso X Z).inv ≫ J.map f ▷ J.obj Z = J.map (f ▷ Z) ≫ (c.μIso Y Z).inv :=
      Functor.OplaxMonoidal.δ_natural_left J f Z
    rw [← comp_whiskerRight_assoc,← h,comp_whiskerRight,assoc,associator_naturality_left,assoc]
  natR X {Y Z} f := by
    let := c.toMonoidal
    change J.map (X ◁ f) ▷ L ≫ (c.μIso X Z).inv ▷ L ≫ (α_ _ _ _).hom =
      ((c.μIso X Y).inv ▷ L ≫ (α_ _ _ _).hom) ≫ J.obj X ◁ J.map f ▷ L
    have h : (c.μIso X Y).inv ≫ J.obj X ◁ J.map f = J.map (X ◁ f) ≫ (c.μIso X Z).inv :=
      Functor.OplaxMonoidal.δ_natural_right J X f
    rw [← comp_whiskerRight_assoc,← h,comp_whiskerRight,assoc,associator_naturality_middle,assoc]
  assocMap X Y Z := by
    let := c.toMonoidal
    have h : (c.μIso (X ⊗ Y) Z).inv ≫ (c.μIso X Y).inv ▷ J.obj Z ≫ (α_ _ _ _).hom =
        J.map (α_ X Y Z).hom ≫ (c.μIso X (Y ⊗ Z)).inv ≫ J.obj X ◁ (c.μIso Y Z).inv :=
      Functor.OplaxMonoidal.associativity J X Y Z
    dsimp only [Functor.comp_obj,Functor.comp_map,tensorRight,
      Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
    calc
      _ = ( (c.μIso (X ⊗ Y) Z).inv ≫ (c.μIso X Y).inv ▷ J.obj Z ≫ (α_ _ _ _).hom) ▷ L ≫
          (α_ _ _ _).hom ≫ J.obj X ◁ (α_ _ _ _).hom := by monoidal
      _ = _ := by rw [h]; monoidal

variable {c} (R : FactorTranslation c)

def lift (x : X ≅ A ⊗ U) : R.run.obj X ≅ J.obj A ⊗ R.run.obj U :=
  R.run.mapIso x ≪≫ R.δ A U

attribute [reassoc] natL natR assocMap

open FactorSquare
@[reassoc] theorem assoc_inv (A B V : C) :
    R.run.map (α_ A B V).inv ≫ (R.δ (A ⊗ B) V).hom ≫ (c.μIso A B).inv ▷ R.run.obj V =
      (R.δ A (B ⊗ V)).hom ≫ J.obj A ◁ (R.δ B V).hom ≫ (α_ _ _ _).inv := by
  apply (cancel_mono (α_ (J.obj A) (J.obj B) (R.run.obj V)).hom).mp
  simp only [assoc,R.assocMap,Iso.inv_hom_id,comp_id]
  rw [← Functor.map_comp_assoc,Iso.inv_hom_id,R.run.map_id,id_comp]

theorem lift_split (x : X ≅ A ⊗ U) (u : U ≅ B ⊗ V) :
    (R.lift (split x u)).hom ≫ (c.μIso A B).inv ▷ R.run.obj V =
      (split (R.lift x) (R.lift u)).hom := by
  simp only [lift,split,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    Functor.mapIso_hom,Functor.map_comp,whiskerLeft_comp,assoc]
  rw [R.assoc_inv,R.natR_assoc]

def mapCross (b : A ⊗ K ≅ K ⊗ B) : J.obj A ⊗ J.obj K ≅ J.obj K ⊗ J.obj B :=
  c.μIso A K ≪≫ J.mapIso b ≪≫ (c.μIso K B).symm

@[reassoc] theorem map_pass (b : A ⊗ K ≅ K ⊗ B) (V : C) :
    R.run.map (pass b V).hom ≫ (R.δ K (B ⊗ V)).hom ≫ J.obj K ◁ (R.δ B V).hom =
      (R.δ A (K ⊗ V)).hom ≫ J.obj A ◁ (R.δ K V).hom ≫
        (pass (mapCross (c := c) b) (R.run.obj V)).hom := by
  simp only [pass,FactorTrees.insert,mapCross,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom,whiskerLeft_id,comp_id,Functor.mapIso_hom,
    Functor.map_comp,comp_whiskerRight,assoc]
  rw [← R.assocMap,R.natL_assoc,← R.assoc_inv_assoc,← comp_whiskerRight_assoc (c.μIso A K).inv,
    Iso.inv_hom_id,id_whiskerRight,id_comp]

theorem map_square {x : X ≅ A ⊗ U} {y : Y ≅ B ⊗ V}
    {b : A ⊗ K ≅ K ⊗ B} {q : U ⟶ K ⊗ V} {f : X ⟶ K ⊗ Y}
    (h : FactorSquare x y b q f) :
    FactorSquare (R.lift x) (R.lift y) (mapCross (c := c) b)
      (R.run.map q ≫ (R.δ K V).hom) (R.run.map f ≫ (R.δ K Y).hom) := by
  unfold FactorSquare at *
  simp only [lift,Iso.trans_hom,Functor.mapIso_hom,whiskerLeft_comp,assoc]
  rw [← R.natR_assoc,← Functor.map_comp_assoc,h,Functor.map_comp,Functor.map_comp,
    assoc,assoc,R.map_pass,R.natR_assoc]

theorem lift_change {x : X ≅ A ⊗ U} {y : X ≅ B ⊗ U}
    (f : A ⟶ B) (h : x.hom ≫ f ▷ U = y.hom) :
    (R.lift x).hom ≫ J.map f ▷ R.run.obj U = (R.lift y).hom := by
  simp only [lift,Iso.trans_hom,Functor.mapIso_hom,assoc]
  rw [← R.natL,← Functor.map_comp_assoc,h]

theorem two_factors (f : A ≅ B ⊗ D) (M : C) :
    (R.δ A M).hom ≫ (J.map f.hom ≫ (c.μIso B D).inv) ▷ R.run.obj M =
      (split (R.lift (whiskerRightIso f M ≪≫ α_ _ _ _)) (R.δ D M)).hom := by
  simp only [lift,split,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,
    Functor.mapIso_hom,Functor.map_comp,comp_whiskerRight,assoc]
  rw [← R.natL_assoc,← R.assocMap_assoc,Iso.hom_inv_id,comp_id]

theorem right_split (f : A ≅ B ⊗ D) (M : C) :
    f.hom ▷ M = (split (whiskerRightIso f M ≪≫ α_ _ _ _) (Iso.refl (D ⊗ M))).hom := by
  simp [split]

end FactorTranslation

end CatLib
