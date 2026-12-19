/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:38:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorPentagon
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Factorizations with coefficients mapped by a tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib.FactorImage
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal
open FactorTrees
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (J : C ⥤ D) [J.Monoidal]
  {X Y Z T M N L F : D} {A B U V W R S K E H : C}
set_option backward.isDefEq.respectTransparency false

/-- Compose factorizations while keeping the tensor product of coefficients in C. -/
def pair (a : J.obj U ⊗ M ≅ X) (b : J.obj V ⊗ L ≅ M) :
    J.obj (U ⊗ V) ⊗ L ≅ X :=
  whiskerRightIso (Functor.Monoidal.μIso J U V).symm L ≪≫ nest a b

theorem pair_hom (a : J.obj U ⊗ M ≅ X) (b : J.obj V ⊗ L ≅ M) :
    (pair J a b).hom = δ J U V ▷ L ≫ (nest a b).hom := rfl

theorem pair_outer (a : J.obj U ⊗ M ≅ X) (a' : J.obj V ⊗ M ≅ Y) (b : J.obj W ⊗ L ≅ M)
    (f : U ⟶ V) (g : X ⟶ Y) (h : a.hom ≫ g = J.map f ▷ M ≫ a'.hom) :
    (pair J a b).hom ≫ g = J.map (f ▷ W) ▷ L ≫ (pair J a' b).hom := by
  rw [pair_hom,pair_hom,assoc,nest_outer _ _ _ _ _ h,← comp_whiskerRight_assoc,
    δ_natural_left,comp_whiskerRight,assoc]

theorem pair_exchange (a : J.obj U ⊗ M ≅ X) (a' : J.obj U ⊗ N ≅ Y)
    (b : J.obj V ⊗ L ≅ M) (b' : J.obj W ⊗ L ≅ N)
    (p : M ⟶ N) (g : X ⟶ Y) (f : V ⟶ W)
    (h : a.hom ≫ g = J.obj U ◁ p ≫ a'.hom) (e : b.hom ≫ p = J.map f ▷ L ≫ b'.hom) :
    (pair J a b).hom ≫ g = J.map (U ◁ f) ▷ L ≫ (pair J a' b').hom := by
  rw [pair_hom,pair_hom,assoc,nest_exchange _ _ _ _ _ _ _ h e,
    ← comp_whiskerRight_assoc,δ_natural_right,comp_whiskerRight,assoc]

theorem pair_assoc (a : J.obj U ⊗ M ≅ X) (b : J.obj V ⊗ N ≅ M) (c : J.obj W ⊗ L ≅ N) :
    (pair J (pair J a b) c).hom =
      J.map (α_ U V W).hom ▷ L ≫ (pair J a (pair J b c)).hom := by
  rw [pair_hom,pair_hom,nest_change _ (nest a b) c _ (pair_hom J a b),
    nest_inner a _ (nest b c) _ (pair_hom J b c),nest_assoc]
  simp only [← comp_whiskerRight_assoc]
  rw [Functor.OplaxMonoidal.associativity]

theorem pair_rev (a : J.obj U ⊗ M ≅ X) (b : J.obj V ⊗ N ≅ M) (c : J.obj W ⊗ L ≅ N) :
    (pair J a (pair J b c)).hom =
      J.map (α_ U V W).inv ▷ L ≫ (pair J (pair J a b) c).hom := by
  rw [pair_assoc,← comp_whiskerRight_assoc,← J.map_comp,Iso.inv_hom_id,J.map_id,
    id_whiskerRight,id_comp]

theorem append_pair (a : J.obj U ⊗ M ≅ X) (b : J.obj V ⊗ L ≅ M) (Z : D) :
    (FactorTrees.append (pair J a b) Z).hom =
      (pair J (FactorTrees.append a Z) (FactorTrees.append b Z)).hom := by
  rw [pair_hom,← append_nest]
  simp only [FactorTrees.append,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,
    pair_hom,comp_whiskerRight,associator_inv_naturality_left_assoc]

theorem slide (a : J.obj U ⊗ T ≅ Z) (d : J.obj V ⊗ M ≅ X)
    (b : J.obj A ⊗ X ≅ X ⊗ J.obj U) (v : J.obj B ⊗ M ≅ M ⊗ J.obj U)
    (f : A ⊗ V ⟶ V ⊗ B)
    (h : (pair J b d).hom = J.map f ▷ M ≫ (pair J (FactorTrees.append d _) v).hom) :
    (pair J (FactorTrees.insert b a) (FactorTrees.append d T)).hom =
      J.map f ▷ (M ⊗ T) ≫ (pair J (FactorTrees.append d Z) (FactorTrees.insert v a)).hom := by
  let r := Functor.LaxMonoidal.μ J A V ≫ J.map f ≫ δ J V B
  have p : (nest b d).hom = r ▷ M ≫ (nest (FactorTrees.append d _) v).hom := by
    rw [pair_hom,pair_hom] at h
    simp only [r,comp_whiskerRight,assoc,← h]
    rw [← comp_whiskerRight_assoc,Functor.Monoidal.μ_δ,id_whiskerRight,id_comp]
  rw [pair_hom,pair_hom,insert_slide _ _ _ _ _ p,← comp_whiskerRight_assoc]
  simp only [r,Functor.Monoidal.δ_μ_assoc,comp_whiskerRight,assoc]

theorem insert_pair (s : J.obj A ⊗ X ≅ X ⊗ J.obj U) (t : J.obj B ⊗ X ≅ X ⊗ J.obj V)
    (u : J.obj R ⊗ X ≅ X ⊗ J.obj (U ⊗ V)) (a : J.obj U ⊗ M ≅ Y) (b : J.obj V ⊗ L ≅ M)
    (f : R ⟶ A ⊗ B)
    (hf : u.hom ≫ X ◁ δ J U V = (J.map f ≫ δ J A B) ▷ X ≫ (stack s t).hom) :
    (FactorTrees.insert u (pair J a b)).hom =
      J.map f ▷ (X ⊗ L) ≫ (pair J (FactorTrees.insert s a) (FactorTrees.insert t b)).hom := by
  rw [pair_hom,← insert_nest]
  simp only [FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,pair_hom,whiskerLeft_comp]
  rw [← associator_naturality_middle_assoc,← comp_whiskerRight_assoc,hf]
  simp only [comp_whiskerRight,assoc,associator_inv_naturality_left_assoc]

end CatLib.FactorImage
