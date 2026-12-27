/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.LineatorUnit
public import CatLib.TensorCategory.Module.RegularBimoduleCenter

/-! # Central objects from colineators

When a translation is given by maps out of a tensor product, the module
functor axioms take the form of three squares of colineators. These
suffice to obtain a bimodule endofunctor of the regular category.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] [MonoidalCategory C] (F : C ⥤ C)

/-- The two invertible colineators of a bimodule endofunctor. -/
structure Colineators where
  left (X Y : C) : F.obj (X ⊗ Y) ≅ X ⊗ F.obj Y
  right (X Y : C) : F.obj (X ⊗ Y) ≅ F.obj X ⊗ Y
  left_first {X X' : C} (f : X ⟶ X') (Y : C) :
    (left X Y).hom ≫ f ▷ F.obj Y = F.map (f ▷ Y) ≫ (left X' Y).hom
  left_second (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (left X Y).hom ≫ X ◁ F.map g = F.map (X ◁ g) ≫ (left X Y').hom
  right_first {X X' : C} (f : X ⟶ X') (Y : C) :
    (right X Y).hom ≫ F.map f ▷ Y = F.map (f ▷ Y) ≫ (right X' Y).hom
  right_second (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (right X Y).hom ≫ F.obj X ◁ g = F.map (X ◁ g) ≫ (right X Y').hom
  left_tensor (X Y Z : C) :
    (left (X ⊗ Y) Z).hom ≫ (α_ X Y (F.obj Z)).hom =
      F.map (α_ X Y Z).hom ≫ (left X (Y ⊗ Z)).hom ≫ X ◁ (left Y Z).hom
  right_tensor (X Y Z : C) :
    (right (X ⊗ Y) Z).hom ≫ (right X Y).hom ▷ Z ≫ (α_ (F.obj X) Y Z).hom =
      F.map (α_ X Y Z).hom ≫ (right X (Y ⊗ Z)).hom
  mixed (X Y Z : C) :
    (right (X ⊗ Y) Z).hom ≫ (left X Y).hom ▷ Z ≫ (α_ X (F.obj Y) Z).hom =
      F.map (α_ X Y Z).hom ≫ (left X (Y ⊗ Z)).hom ≫ X ◁ (right Y Z).hom

namespace Colineators
variable {F} (d : Colineators F)

omit [MonoidalCategory C] in
theorem inverse_square {A B U V : C} (i : A ≅ B) (j : U ≅ V)
    {f : A ⟶ U} {g : B ⟶ V} (e : i.hom ≫ g = f ≫ j.hom) :
    g ≫ j.inv = i.inv ≫ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc,e,Category.assoc,Iso.hom_inv_id,Category.comp_id]

@[instance_reducible] def onLeft : F.LeftLinear C :=
  ModuleLineator.ofTensor F (fun X Y => (d.left X Y).symm)
    (fun f Y => inverse_square _ _ (d.left_first f Y)) (fun X _ _ g => inverse_square _ _ (d.left_second X g))
    (by
      intro X Y Z
      exact congrArg Iso.inv (show d.left (X ⊗ Y) Z ≪≫ α_ X Y (F.obj Z) =
        F.mapIso (α_ X Y Z) ≪≫ d.left X (Y ⊗ Z) ≪≫ whiskerLeftIso X (d.left Y Z) from
        Iso.ext (d.left_tensor X Y Z)) |>.trans (Category.assoc _ _ _))

@[instance_reducible] def onRight : F.LeftLinear Cᴹᵒᵖ :=
  ModuleLineator.ofTensor F (fun X m => (d.right m X.unmop).symm)
    (fun f m => inverse_square _ _ (d.right_second m f.unmop)) (fun X _ _ g => inverse_square _ _ (d.right_first g X.unmop))
    (by
      intro X Y Z
      have e := inverse_square (d.right (Z ⊗ Y.unmop) X.unmop ≪≫ whiskerRightIso (d.right Z Y.unmop) X.unmop)
        (d.right Z (Y.unmop ⊗ X.unmop)) (f := F.map (α_ Z Y.unmop X.unmop).hom)
        (g := (α_ (F.obj Z) Y.unmop X.unmop).hom)
        ((Category.assoc _ _ _).trans (d.right_tensor Z Y.unmop X.unmop))
      exact e.trans (Category.assoc _ _ _))

/-- The colineators determine a bimodule endofunctor, without separate
assumptions on their values at the unit. -/
def bimodule : BimoduleFunctor C C C C where
  toFunctor := F
  linear := d.onLeft
  rightLinear := d.onRight
  interchange X Y Z := by
    have h := congrArg Iso.inv (show
        d.right (X ⊗ Y) Z ≪≫ whiskerRightIso (d.left X Y) Z ≪≫ α_ X (F.obj Y) Z =
        F.mapIso (α_ X Y Z) ≪≫ d.left X (Y ⊗ Z) ≪≫ whiskerLeftIso X (d.right Y Z) from
        Iso.ext (d.mixed X Y Z))
    simp only [Iso.trans_inv,whiskerRightIso_inv,whiskerLeftIso_inv,Functor.mapIso_inv,Category.assoc] at h
    exact h

end Colineators
end CatLib.BimoduleFunctor
