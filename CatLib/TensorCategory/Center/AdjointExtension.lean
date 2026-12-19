/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:42:52 +08:00
-/
module

public import CatLib.TensorCategory.Center.AdjointFamilies

/-! # Adjoining an independent variable to a tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd.Strands
open CategoryTheory MonoidalCategory Category FusionCenter CentralEnd
open scoped MonoidalCategory CategoryTheory.Prod
set_option maxHeartbeats 180000
attribute [local instance 2000] RightRigidCategory.rightDual
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (P : Presentation C)
set_option quotPrecheck false
local notation "Z" => I.obj (𝟙_ C)
local notation "A" => (I.obj (𝟙_ C)).1
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] (G H : D ⥤ C)

/-- Add a final independent tensor argument. -/
def extend : D × C ⥤ C := G.prod (𝟭 C) ⋙ tensor C

def fiber (f : extend G ⟶ extend H) (w : D) :
    tensorLeft (G.obj w) ⟶ tensorLeft (H.obj w) where
  app X := f.app (w,X)
  naturality X Y g := by
    have h := f.naturality (𝟙 w ×ₘ g)
    change (G.map (𝟙 w) ⊗ₘ g) ≫ _ = _ ≫ (H.map (𝟙 w) ⊗ₘ g) at h
    rw [G.map_id,H.map_id,id_tensorHom,id_tensorHom] at h
    exact h

omit [RigidCategory C] in
private theorem fiber_change (f : extend G ⟶ extend H) {w w' : D} (h : w ⟶ w') (X : C) :
    G.map h ▷ X ≫ (fiber G H f w').app X =
      (fiber G H f w).app X ≫ H.map h ▷ X := by
  have e := f.naturality (h ×ₘ 𝟙 X)
  change (G.map h ⊗ₘ 𝟙 X) ≫ _ = _ ≫ (H.map h ⊗ₘ 𝟙 X) at e
  rw [tensorHom_id,tensorHom_id] at e
  exact e

def out (f : G ⟶ H ⋙ tensorLeft A) : extend G ⟶ extend H where
  app w := (slideEquiv a P _ _ (f.app w.1)).app w.2
  naturality w w' g := by
    let X := w.2
    let Y := w'.2
    let t := slideEquiv a P _ _ (f.app w'.1)
    have h : G.map g.1 ≫ f.app w'.1 = f.app w.1 ≫ A ◁ H.map g.1 := f.naturality _
    have e : G.map g.1 ▷ X ≫ t.app X =
        (slideEquiv a P _ _ (f.app w.1)).app X ≫ H.map g.1 ▷ X := by
      unfold t
      rw [slideEquiv_app,slideEquiv_app,← comp_whiskerRight_assoc,h,
        comp_whiskerRight,assoc,slide_natural,assoc]
    have n : G.obj w'.1 ◁ g.2 ≫ t.app Y = t.app X ≫ H.obj w'.1 ◁ g.2 := t.naturality _
    change (G.map g.1 ⊗ₘ g.2) ≫ t.app Y = _ ≫ (H.map g.1 ⊗ₘ g.2)
    rw [tensorHom_def,tensorHom_def,assoc,n,← assoc,e,assoc]

def back (f : extend G ⟶ extend H) : G ⟶ H ⋙ tensorLeft A where
  app w := (slideEquiv a P _ _).symm (fiber G H f w)
  naturality w w' g := by
    let t := fun x => (slideEquiv a P _ _).symm (fiber G H f x)
    have e (x : D) (X : C) : t x ▷ X ≫ slide a (H.obj x) X = (fiber G H f x).app X := by
      unfold t
      rw [← slideEquiv_app a P,Equiv.apply_symm_apply]
    change G.map g ≫ t w' = t w ≫ A ◁ H.map g
    apply (slideEquiv a P _ _).injective
    ext X
    rw [slideEquiv_app,slideEquiv_app,comp_whiskerRight,comp_whiskerRight,
      assoc,assoc,slide_natural,e,← assoc,e]
    exact fiber_change G H f g X

/-- The action of a final adjoint strand is universal, naturally in
all the earlier variables. -/
def extendEquiv : (G ⟶ H ⋙ tensorLeft A) ≃ (extend G ⟶ extend H) where
  toFun := out a P G H
  invFun := back a P G H
  left_inv f := by
    ext w
    exact (slideEquiv a P (G.obj w) (H.obj w)).symm_apply_apply (f.app w)
  right_inv f := by
    ext w
    exact NatTrans.congr_app ((slideEquiv a P _ _).apply_symm_apply (fiber G H f w.1)) w.2

theorem extendEquiv_app (f : G ⟶ H ⋙ tensorLeft A) (w : D × C) :
    (extendEquiv a P G H f).app w = f.app w.1 ▷ w.2 ≫ slide a (H.obj w.1) w.2 :=
  slideEquiv_app a P _ _

end CatLib.CentralEnd.Strands
