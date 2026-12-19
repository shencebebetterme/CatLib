/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:41:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorFunctorEdges
public import CatLib.CategoryTheory.Monoidal.FactorEvaluation

/-! # Evaluating two factors after a change of coefficients -/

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

def join (E : C) (M : D) (b : J.obj W ⊗ L ≅ X ⊗ M) (s : J.obj A ⊗ X ≅ X ⊗ J.obj U) :
    J.obj (E ⊗ A ⊗ W) ⊗ L ≅ (J.obj E ⊗ X) ⊗ (J.obj U ⊗ M) :=
  pair J (FactorTrees.append (Iso.refl _) _) (liftPair J (Iso.refl _) b s)

theorem subst_left (a : J.obj U ⊗ M ≅ Y) (b : J.obj W ⊗ L ≅ M ⊗ N)
    (s : J.obj A ⊗ M ≅ M ⊗ J.obj V) :
    (join J U N b s).hom ≫ a.hom ▷ (J.obj V ⊗ N) =
      (pair J (FactorTrees.append a _) (liftPair J (Iso.refl _) b s)).hom := by
  unfold join
  rw [pair_hom,pair_hom,assoc]
  congr 1
  simpa only [id_whiskerRight,id_comp] using
    append_outer (Iso.refl _) a (liftPair J (Iso.refl _) b s) (𝟙 _) a.hom (by simp)

theorem subst_right (E : C) (a : J.obj U ⊗ M ≅ Y) (b : J.obj W ⊗ L ≅ X ⊗ M)
    (s : J.obj A ⊗ X ≅ X ⊗ J.obj U) :
    (join J E M b s).hom ≫ (J.obj E ⊗ X) ◁ a.hom =
      (pair J (FactorTrees.append (Iso.refl _) _) (liftPair J a b s)).hom := by
  dsimp only [join,pair,liftPair,nest,FactorTrees.append,FactorTrees.insert,Iso.refl_hom,
    Iso.trans_hom,whiskerLeftIso_hom,whiskerRightIso_hom,Iso.symm_hom]
  monoidal

theorem join_hom (E : C) (M : D) (b : J.obj W ⊗ L ≅ X ⊗ M) (s : J.obj A ⊗ X ≅ X ⊗ J.obj U) :
    (join J E M b s).hom =
      (δ J E (A ⊗ W) ≫ J.obj E ◁ δ J A W) ▷ L ≫ (joinPair (J.obj E) M b s).hom := by
  unfold join liftPair joinPair
  rw [pair_hom,nest_inner _ _ _ _ (pair_hom J _ _),comp_whiskerRight,assoc]
  rfl

theorem join_natural (b : J.obj W ⊗ L ≅ X ⊗ M) (s : J.obj A ⊗ X ≅ X ⊗ J.obj U)
    (t : J.obj B ⊗ X ≅ X ⊗ J.obj V)
    (f : E ⟶ H) (r : U ⟶ V) (p : A ⟶ B)
    (h : J.map p ▷ X ≫ t.hom = s.hom ≫ X ◁ J.map r) :
    J.map (f ⊗ₘ (p ▷ W)) ▷ L ≫ (join J H M b t).hom =
      (join J E M b s).hom ≫ ((J.map f ▷ X) ⊗ₘ (J.map r ▷ M)) := by
  rw [join_hom,join_hom,assoc,← joinPair_natural _ _ _ _ _ _ h]
  simp only [← comp_whiskerRight_assoc]
  rw [← assoc,← δ_natural,assoc,assoc (δ J E (A ⊗ W))]
  simp only [← id_tensorHom,tensorHom_comp_tensorHom,comp_id,id_comp,δ_natural_left]

end CatLib.FactorImage
