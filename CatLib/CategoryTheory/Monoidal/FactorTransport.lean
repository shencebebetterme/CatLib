/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:51:03 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorTrees

/-! # Composing tensor factorizations and transporting them through an object -/

@[expose] public section
noncomputable section
namespace CatLib.FactorTrees
open CategoryTheory MonoidalCategory Category
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z T U V W M L N A B D E F H K Q R S : C}
set_option backward.isDefEq.respectTransparency false

/-- Compose two factorizations with a distinguished last object. -/
def nest (a : U ⊗ M ≅ X) (b : V ⊗ L ≅ M) : (U ⊗ V) ⊗ L ≅ X :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ b ≪≫ a

def append (a : U ⊗ M ≅ X) (Z : C) : U ⊗ (M ⊗ Z) ≅ X ⊗ Z :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso a _

def insert (s : A ⊗ X ≅ X ⊗ U) (a : U ⊗ M ≅ Y) : A ⊗ (X ⊗ M) ≅ X ⊗ Y :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso s _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ a

def liftRight (a : U ⊗ M ≅ Y) (b : V ⊗ L ≅ X ⊗ M) (s : A ⊗ X ≅ X ⊗ U) :
    (A ⊗ V) ⊗ L ≅ X ⊗ Y := nest (insert s a) b

def stack (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ V) :
    (A ⊗ B) ⊗ X ≅ X ⊗ (U ⊗ V) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ t ≪≫ insert s (Iso.refl _)

def across (s : A ⊗ X ≅ X ⊗ B) (t : B ⊗ Y ≅ Y ⊗ U) :
    A ⊗ (X ⊗ Y) ≅ (X ⊗ Y) ⊗ U := insert s t ≪≫ (α_ _ _ _).symm

theorem nest_assoc (a : U ⊗ M ≅ X) (b : V ⊗ N ≅ M) (c : W ⊗ L ≅ N) :
    (nest (nest a b) c).hom = (α_ U V W).hom ▷ L ≫ (nest a (nest b c)).hom := by
  simp only [nest,Iso.trans_hom,whiskerLeftIso_hom,whiskerLeft_comp,assoc]
  rw [associator_naturality_right_assoc, pentagon_assoc]

theorem nest_outer (a : U ⊗ M ≅ X) (a' : V ⊗ M ≅ Y) (b : W ⊗ L ≅ M)
    (f : U ⟶ V) (g : X ⟶ Y) (h : a.hom ≫ g = f ▷ M ≫ a'.hom) :
    (nest a b).hom ≫ g = f ▷ W ▷ L ≫ (nest a' b).hom := by
  simp only [nest,Iso.trans_hom,whiskerLeftIso_hom,assoc]
  rw [h,whisker_exchange_assoc,associator_naturality_left_assoc]

theorem nest_inner (a : U ⊗ M ≅ X) (b : V ⊗ L ≅ M) (b' : W ⊗ L ≅ M)
    (f : V ⟶ W) (h : b.hom = f ▷ L ≫ b'.hom) :
    (nest a b).hom = (U ◁ f) ▷ L ≫ (nest a b').hom := by
  simp only [nest,Iso.trans_hom,whiskerLeftIso_hom,h,whiskerLeft_comp,assoc]
  rw [associator_naturality_middle_assoc]

theorem lift_natural (a : U ⊗ M ≅ Y) (a' : V ⊗ M ≅ Z) (b : W ⊗ L ≅ X ⊗ M)
    (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ V)
    (f : U ⟶ V) (g : Y ⟶ Z) (p : A ⟶ B)
    (h : a.hom ≫ g = f ▷ M ≫ a'.hom) (e : p ▷ X ≫ t.hom = s.hom ≫ X ◁ f) :
    (liftRight a b s).hom ≫ X ◁ g = p ▷ W ▷ L ≫ (liftRight a' b t).hom := by
  apply nest_outer
  simp only [insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc]
  rw [← whiskerLeft_comp,h,whiskerLeft_comp,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,← e,comp_whiskerRight,assoc,associator_inv_naturality_left_assoc]

theorem insert_append (s : A ⊗ X ≅ X ⊗ U) (a : U ⊗ M ≅ Y) (Z : C) :
    (insert s (append a Z)).hom ≫ (α_ X Y Z).inv =
      A ◁ (α_ X M Z).inv ≫ (append (insert s a) Z).hom := by
  dsimp only [append,insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
  monoidal

theorem insert_insert (s : A ⊗ X ≅ X ⊗ B) (t : B ⊗ Y ≅ Y ⊗ U) (a : U ⊗ M ≅ Z) :
    (insert s (insert t a)).hom ≫ (α_ X Y Z).inv =
      A ◁ (α_ X Y M).inv ≫ (insert (across s t) a).hom := by
  dsimp only [across,insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
  monoidal


theorem insert_nest (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ V)
    (a : U ⊗ M ≅ Y) (b : V ⊗ L ≅ M) :
    (insert (stack s t) (nest a b)).hom = (nest (insert s a) (insert t b)).hom := by
  dsimp only [stack,insert,nest,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom]
  calc
    _ = (α_ _ _ _).hom ≫ A ◁ ((α_ _ _ _).inv ≫ t.hom ▷ L ≫ (α_ X V L).hom) ≫
      (α_ _ _ _).inv ≫ (s.hom ▷ (V ⊗ L) ≫ (X ⊗ U) ◁ b.hom) ≫
      (α_ _ _ _).hom ≫ X ◁ a.hom := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal


theorem append_nest (a : U ⊗ M ≅ X) (b : V ⊗ L ≅ M) (Z : C) :
    (append (nest a b) Z).hom = (nest (append a Z) (append b Z)).hom := by
  dsimp only [append,nest,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
  monoidal

theorem insert_slide (a : U ⊗ T ≅ Z) (d : V ⊗ M ≅ X)
    (b : A ⊗ X ≅ X ⊗ U) (v : B ⊗ M ≅ M ⊗ U) (f : A ⊗ V ⟶ V ⊗ B)
    (h : (nest b d).hom = f ▷ M ≫ (nest (append d U) v).hom) :
    (nest (insert b a) (append d T)).hom =
      f ▷ (M ⊗ T) ≫ (nest (append d Z) (insert v a)).hom := by
  calc
    _ = (α_ _ _ _).inv ≫ (nest b d).hom ▷ T ≫ (α_ _ _ _).hom ≫ X ◁ a.hom := by
      dsimp only [append,nest,insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
      monoidal
    _ = f ▷ (M ⊗ T) ≫ (α_ _ _ _).inv ≫ (α_ V B M).hom ▷ T ≫
        (V ◁ v.hom) ▷ T ≫ (α_ _ _ _).hom ≫ V ◁ (α_ M U T).hom ≫ (α_ _ _ _).inv ≫
        (d.hom ▷ (U ⊗ T) ≫ X ◁ a.hom) := by
      rw [h]
      dsimp only [append,nest,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [nest,append,insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
      monoidal

theorem lift_split (a : U ⊗ M ≅ Y) (b : V ⊗ N ≅ M) (c : W ⊗ L ≅ X ⊗ N)
    (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ V) (u : D ⊗ X ≅ X ⊗ (U ⊗ V))
    (f : D ⟶ A ⊗ B) (hf : u.hom = f ▷ X ≫ (stack s t).hom) :
    (liftRight (nest a b) c u).hom =
      f ▷ W ▷ L ≫ (α_ A B W).hom ▷ L ≫ (nest (insert s a) (liftRight b c t)).hom := by
  have e : (liftRight (nest a b) c u).hom =
      f ▷ W ▷ L ≫ (liftRight (nest a b) c (stack s t)).hom := by
    simpa only [whiskerLeft_id,id_whiskerRight,comp_id,id_comp] using
      lift_natural (nest a b) (nest a b) c u (stack s t) (𝟙 _) (𝟙 _) f
        (by simp) (by simp [hf])
  rw [e]
  unfold liftRight
  rw [← nest_assoc,Iso.ext (insert_nest s t a b)]


theorem nest_exchange (a : U ⊗ M ≅ X) (a' : U ⊗ N ≅ Y) (b : V ⊗ L ≅ M) (b' : W ⊗ L ≅ N)
    (p : M ⟶ N) (g : X ⟶ Y) (f : V ⟶ W)
    (h : a.hom ≫ g = U ◁ p ≫ a'.hom) (e : b.hom ≫ p = f ▷ L ≫ b'.hom) :
    (nest a b).hom ≫ g = (U ◁ f) ▷ L ≫ (nest a' b').hom := by
  simp only [nest,Iso.trans_hom,whiskerLeftIso_hom,assoc]
  rw [h,← whiskerLeft_comp_assoc,e,whiskerLeft_comp,assoc,associator_naturality_middle_assoc]

theorem nest_rev (a : U ⊗ M ≅ X) (b : V ⊗ N ≅ M) (c : W ⊗ L ≅ N) :
    (nest a (nest b c)).hom = (α_ U V W).inv ▷ L ≫ (nest (nest a b) c).hom := by
  rw [nest_assoc,← comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,id_comp]

end CatLib.FactorTrees
