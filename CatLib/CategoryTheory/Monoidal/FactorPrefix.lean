/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:15:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FactorSplitting

/-! # Adjoining a neutral prefix in the crossed-product pentagon -/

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

theorem regroup (x : X ≅ A ⊗ U)
    (a : U ≅ M ⊗ T) (b : T ≅ L ⊗ W) (q : U ≅ K ⊗ V) (d : V ≅ D ⊗ W) (p : M ⊗ L ⟶ K ⊗ D)
    (e : (split a b).hom ≫ p ▷ W = (split q d).hom) :
    (split (split x a) b).hom ≫
      ((α_ A M L).hom ≫ A ◁ p ≫ (α_ A K D).inv) ▷ W = (split (split x q) d).hom := by
  apply (cancel_mono ((α_ A K D).hom ▷ W)).mp
  rw [split_assoc x q d,assoc,← comp_whiskerRight,assoc,assoc,Iso.inv_hom_id,comp_id,
    comp_whiskerRight,← assoc,split_assoc,split_right x p e]

theorem outer_prefix (A : C) (a : U ⟶ T) (b : T ≅ M ⊗ W)
    (q : U ≅ K ⊗ V) (d : V ≅ D ⊗ W) (p : M ⟶ K ⊗ D)
    (e : a ≫ b.hom ≫ p ▷ W = (split q d).hom) :
    A ◁ a ≫ (A ◁ b.hom ≫ (α_ A M W).inv) ≫ (A ◁ p ≫ (α_ A K D).inv) ▷ W =
      (A ◁ q.hom ≫ (α_ A K V).inv) ≫ (A ⊗ K) ◁ d.hom ≫ (α_ _ _ _).inv := by
  rw [comp_whiskerRight,assoc,← associator_inv_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,assoc a,e]
  dsimp only [split,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom]
  monoidal

variable {J : C ⥤ C} {c : J.CoreMonoidal} (R : FactorTranslation c)

theorem inner_prefix (A : C) (a : U ≅ M ⊗ T) (b : R.run.obj T ≅ L ⊗ W)
    (q : R.run.obj U ≅ K ⊗ V) (d : V ≅ D ⊗ W) (p : J.obj M ⊗ L ⟶ K ⊗ D)
    (e : R.run.map a.hom ≫ (split (R.δ M T) b).hom ≫ p ▷ W = (split q d).hom) :
    R.run.map (A ◁ a.hom ≫ (α_ A M T).inv) ≫
      (split (R.δ (A ⊗ M) T) b).hom ≫
        ((c.μIso A M).inv ▷ L ≫ (α_ _ _ _).hom ≫ J.obj A ◁ p ≫ (α_ _ _ _).inv) ▷ W =
      (split (split (R.δ A U) q) d).hom := by
  have ea : (split (R.lift a) b).hom ≫ p ▷ W = (split q d).hom := by
    simpa only [split,FactorTranslation.lift,Iso.trans_hom,Functor.mapIso_hom,assoc] using e
  have h₁ := R.lift_split (Iso.refl (A ⊗ U)) a
  have h : (R.lift (split (Iso.refl (A ⊗ U)) a)).hom ≫
      (c.μIso A M).inv ▷ R.run.obj T = (split (R.δ A U) (R.lift a)).hom := by
    simpa only [split,FactorTranslation.lift,Iso.trans_hom,Functor.mapIso_hom,Iso.refl_hom,
      R.run.map_id,id_comp] using h₁
  have t := split_left b _ h
  refine Eq.trans ?_ ((congrArg (· ≫ _) t).trans (regroup (R.δ A U) (R.lift a) b q d p ea))
  simp only [split,FactorTranslation.lift,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    Functor.mapIso_hom,Iso.refl_hom,id_comp,comp_whiskerRight,assoc]

end CatLib.FactorSquare
