/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:34:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorPentagon

/-! # Evaluating substituted factors with a final line -/

@[expose] public section
noncomputable section
namespace CatLib.FactorTrees
open CategoryTheory MonoidalCategory Category
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z T U V W M L N A B D E F H K Q R S : C}
open FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

def joinPair (D : C) (M : C) (b : W ⊗ L ≅ X ⊗ M) (s : A ⊗ X ≅ X ⊗ U) :
    (D ⊗ A ⊗ W) ⊗ L ≅ (D ⊗ X) ⊗ (U ⊗ M) :=
  nest (FactorTrees.append (Iso.refl _) _) (liftRight (Iso.refl _) b s)

theorem subst_left (a : U ⊗ M ≅ Y) (b : W ⊗ L ≅ M ⊗ N) (s : A ⊗ M ≅ M ⊗ V) :
    (joinPair U N b s).hom ≫ a.hom ▷ (V ⊗ N) =
      (nest (FactorTrees.append a _) (liftRight (Iso.refl _) b s)).hom := by
  simpa only [id_whiskerRight,id_comp] using!
    append_outer (Iso.refl _) a (liftRight (Iso.refl _) b s) (𝟙 U) a.hom (by simp)

theorem subst_right (D : C) (a : U ⊗ M ≅ Y) (b : W ⊗ L ≅ X ⊗ M) (s : A ⊗ X ≅ X ⊗ U) :
    (joinPair D M b s).hom ≫ (D ⊗ X) ◁ a.hom =
      (nest (FactorTrees.append (Iso.refl _) _) (liftRight a b s)).hom := by
  dsimp only [joinPair,nest,liftRight,FactorTrees.append,FactorTrees.insert,Iso.refl_hom,
    Iso.trans_hom,whiskerLeftIso_hom,whiskerRightIso_hom,Iso.symm_hom]
  monoidal

theorem joinPair_natural (b : W ⊗ L ≅ X ⊗ M) (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ V)
    (f : D ⟶ E) (r : U ⟶ V) (p : A ⟶ B)
    (h : p ▷ X ≫ t.hom = s.hom ≫ X ◁ r) :
    (f ⊗ₘ (p ▷ W)) ▷ L ≫ (joinPair E M b t).hom =
      (joinPair D M b s).hom ≫ ((f ▷ X) ⊗ₘ (r ▷ M)) := by
  have m := lift_natural (Iso.refl _) (Iso.refl _) b s t r (r ▷ M) p (by simp) h
  rw [tensorHom_def,tensorHom_def,comp_whiskerRight,assoc,← assoc (joinPair D M b s).hom]
  have n := append_outer (Iso.refl _) (Iso.refl _) (liftRight (Iso.refl _) b s)
    f (f ▷ X) (by simp)
  unfold joinPair
  rw [n,assoc]
  congr 1
  symm
  exact nest_exchange _ _ _ _ (X ◁ (r ▷ M)) _ _ (by
    simp only [FactorTrees.append, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Iso.refl_hom, id_whiskerRight, comp_id, associator_inv_naturality_right]) m

end CatLib.FactorTrees
