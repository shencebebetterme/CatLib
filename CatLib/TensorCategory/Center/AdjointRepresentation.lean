/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:44:29 +08:00
-/
module

public import CatLib.TensorCategory.Center.AdjointExtension

/-! # Representing natural actions on tensor products -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd.Strands
open CategoryTheory MonoidalCategory Category FusionCenter CentralEnd
open scoped MonoidalCategory CategoryTheory.Prod
set_option maxHeartbeats 700000
attribute [local instance 2000] RightRigidCategory.rightDual
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (P : Presentation C)
set_option quotPrecheck false
local notation "Z" => I.obj (𝟙_ C)
local notation "A" => (I.obj (𝟙_ C)).1
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D]

/-- An object representing all actions on a functor, with the universal
family recorded for computing the correspondence. -/
structure Actions (T : D ⥤ C) (W : C) where
  ev (w : D) : W ⊗ T.obj w ⟶ T.obj w
  equiv (M : C) : (M ⟶ W) ≃ (T ⋙ tensorLeft M ⟶ T)
  app {M : C} (f : M ⟶ W) (w : D) : (equiv M f).app w = f ▷ T.obj w ≫ ev w

def first : Actions (𝟭 C) A where
  ev := evaluation a
  equiv := families a P
  app := families_app a P

variable {T : D ⥤ C} {W : C} (h : Actions T W)

def varied (M N : C) : (M ⟶ N ⊗ W) ≃ (T ⋙ tensorLeft M ⟶ T ⋙ tensorLeft N) :=
  (tensorLeftHomEquiv M N (Nᘁ) W).symm.trans <|
    (h.equiv ((Nᘁ) ⊗ M)).trans <|
      ((DavydovYetter.tensorParameter T (Nᘁ) M).homCongr (Iso.refl _)).trans
        (((tensorLeftAdjunction N (Nᘁ)).whiskerRight D).homEquiv _ _)

theorem varied_app {M N : C} (f : M ⟶ N ⊗ W) (w : D) :
    (varied h M N f).app w =
      f ▷ T.obj w ≫ (α_ N W (T.obj w)).hom ≫ N ◁ h.ev w := by
  simp only [varied,Equiv.trans_apply,Iso.homCongr_apply,Iso.refl_hom,comp_id]
  erw [DavydovYetter.mate_app,tensorLeftAdjunction,Adjunction.mkOfHomEquiv_homEquiv]
  rw [NatTrans.comp_app,h.app]
  exact DavydovYetter.mate_tensor_eval f (h.ev w)

/-- The output for (w,X) is obtained by acting on T(w), crossing the
last remaining strand past T(w), and evaluating that strand at X. -/
def nextEval (w : D × C) : (A ⊗ W) ⊗ (extend T).obj w ⟶ (extend T).obj w :=
  (α_ (A ⊗ W) (T.obj w.1) w.2).inv ≫
    ((α_ A W (T.obj w.1)).hom ≫ A ◁ h.ev w.1) ▷ w.2 ≫ slide a (T.obj w.1) w.2

def more (M : C) : extend (T ⋙ tensorLeft M) ≅ extend T ⋙ tensorLeft M :=
  NatIso.ofComponents (fun w => α_ M (T.obj w.1) w.2) fun g => by
    change ((M ◁ T.map g.1) ⊗ₘ g.2) ≫ _ = _ ≫ M ◁ (T.map g.1 ⊗ₘ g.2)
    simpa only [id_tensorHom] using associator_naturality (𝟙 M) (T.map g.1) g.2

def appendAction : Actions (extend T) (A ⊗ W) where
  ev := nextEval a h
  equiv M := (varied h M A).trans <| (extendEquiv a P (T ⋙ tensorLeft M) T).trans
    (Iso.homCongr (more (T := T) M) (Iso.refl _))
  app {M} f w := by
    simp only [Equiv.trans_apply,Iso.homCongr_apply,Iso.refl_hom,comp_id,
      NatTrans.comp_app,extendEquiv_app,varied_app]
    change (α_ M (T.obj w.1) w.2).inv ≫ _ = f ▷ (T.obj w.1 ⊗ w.2) ≫ _
    unfold nextEval
    simp only [comp_whiskerRight,assoc,associator_inv_naturality_left_assoc]

end CatLib.CentralEnd.Strands
