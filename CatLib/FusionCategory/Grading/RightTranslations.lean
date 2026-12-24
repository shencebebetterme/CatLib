/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:58:59 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeTranslations

/-!
# Right tensoring by a relative central object

The functor of Gelaki–Naidu–Nikshych, (20), has left lineator given by
the inverse associator and right lineator given by the half-braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits MonoidalOpposite
open scoped Classical MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
    {g h l : G}
local notation "D" => γ.Component 1
local notation "Q" g:max => γ.component k C g
local notation "M" g:max => γ.Component g
local notation "H" g:max l:max => ModuleFunctor (γ.Component 1)ᴹᵒᵖ (γ.Component g) (γ.Component l)
local notation "B" g:max l:max => BimoduleFunctor (γ.Component 1) (γ.Component 1)
    (γ.Component g) (γ.Component l)
open TensorLineator MonoidalLeftAction
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "S" h:max => γ.relativeSupport h
local notation "ZC" h:max => γ.RelativePiece h
set_option maxHeartbeats 700000

/-- The restriction of right tensoring. -/
def tensorOnRight (e : g*h = l) (Z : ZC h) : M g ⥤ M l where
  obj X := ⟨X.obj ⊗ Z.obj.1, e ▸ γ.tensor_support X.property Z.property⟩
  map f := (Q l).homMk (f.hom ▷ Z.obj.1)
  map_id _ := (Q l).hom_ext (id_whiskerRight ..)
  map_comp _ _ := (Q l).hom_ext (comp_whiskerRight ..)

/-- The ordinary left module structure on right tensoring. -/
@[instance_reducible] def tensorOnRightLeft (e : g*h = l) (Z : ZC h) :
    (γ.tensorOnRight e Z).LeftLinear D := by
  refine ModuleLineator.ofTensor (γ.tensorOnRight e Z)
    (fun A X => (Q l).isoMk (α_ A.obj X.obj Z.obj.1).symm) ?_ ?_ ?_
  · intro A A' f X
    exact (Q l).hom_ext (associator_inv_naturality_left f.hom _ _)
  · intro A X X' f
    exact (Q l).hom_ext (associator_inv_naturality_middle _ f.hom _)
  · intro A B' X
    apply (Q l).hom_ext
    change (α_ A.obj B'.obj (X.obj ⊗ Z.obj.1)).inv ≫ (α_ _ _ _).inv =
      A.obj ◁ (α_ B'.obj X.obj Z.obj.1).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ Z.obj.1
    monoidal

/-- Slide a right acting object past the relative central object. -/
def rightComparison (Z : R) (A : D) (X : C) :
    (X ⊗ Z.1) ⊗ A.obj ≅ (X ⊗ A.obj) ⊗ Z.1 :=
  α_ X Z.1 A.obj ≪≫ (tensorLeft X).mapIso (Z.2.β A) ≪≫ (α_ X A.obj Z.1).symm

theorem rightComparison_hom (Z : R) (A : D) (X : C) :
    (γ.rightComparison Z A X).hom =
      (α_ X Z.1 A.obj).hom ≫ X ◁ (Z.2.β A).hom ≫ (α_ X A.obj Z.1).inv := rfl

@[reassoc] theorem rightComparison_natural (Z : R) (A : D) {X X' : C} (f : X ⟶ X') :
    f ▷ Z.1 ▷ A.obj ≫ (γ.rightComparison Z A X').hom =
      (γ.rightComparison Z A X).hom ≫ (f ▷ A.obj) ▷ Z.1 := by
  erw [rightComparison_hom, rightComparison_hom, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left, Category.assoc, Category.assoc]
  rfl

/-- The right lineator, with its tensor condition supplied by the relative hexagon. -/
@[instance_reducible] def tensorOnRightRight (e : g*h = l) (Z : ZC h) :
    (γ.tensorOnRight e Z).LeftLinear (D)ᴹᵒᵖ := by
  refine ModuleLineator.ofTensor (γ.tensorOnRight e Z)
    (fun A X => (Q l).isoMk (γ.rightComparison Z.obj A.unmop X.obj)) ?_ ?_ ?_
  · intro A A' f X
    apply (Q l).hom_ext
    change (X.obj ⊗ Z.obj.1) ◁ f.unmop.hom ≫ (γ.rightComparison Z.obj A'.unmop X.obj).hom =
      (γ.rightComparison Z.obj A.unmop X.obj).hom ≫ (X.obj ◁ f.unmop.hom) ▷ Z.obj.1
    rw [rightComparison_hom, rightComparison_hom, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc]
    erw [Z.obj.2.naturality f.unmop, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle, Category.assoc, Category.assoc]
    rfl
  · intro A X X' f
    exact (Q l).hom_ext (γ.rightComparison_natural Z.obj A.unmop f.hom)
  · intro A B' X
    apply (Q l).hom_ext
    change (α_ (X.obj ⊗ Z.obj.1) B'.unmop.obj A.unmop.obj).hom ≫
        (γ.rightComparison Z.obj (B'.unmop ⊗ A.unmop) X.obj).hom =
      (γ.rightComparison Z.obj B'.unmop X.obj).hom ▷ A.unmop.obj ≫
        (γ.rightComparison Z.obj A.unmop (X.obj ⊗ B'.unmop.obj)).hom ≫
        (α_ X.obj B'.unmop.obj A.unmop.obj).hom ▷ Z.obj.1
    rw [rightComparison_hom, rightComparison_hom, rightComparison_hom,
      RelativeCenter.inclusion_hexagon]
    monoidal

/-- Right tensoring as a bimodule functor. -/
def rightTensorBimodule (e : g*h = l) (Z : ZC h) : B g l where
  toFunctor := γ.tensorOnRight e Z
  linear := γ.tensorOnRightLeft e Z
  rightLinear := γ.tensorOnRightRight e Z
  interchange A X Y := by
    apply (Q l).hom_ext
    change (α_ A.obj (X.obj ⊗ Z.obj.1) Y.obj).inv ≫ (α_ A.obj X.obj Z.obj.1).inv ▷ Y.obj ≫
      (γ.rightComparison Z.obj Y (A.obj ⊗ X.obj)).hom =
      A.obj ◁ (γ.rightComparison Z.obj Y X.obj).hom ≫
        (α_ A.obj (X.obj ⊗ Y.obj) Z.obj.1).inv ≫ (α_ A.obj X.obj Y.obj).inv ▷ Z.obj.1
    rw [rightComparison_hom, rightComparison_hom]
    monoidal

/-- The functor `R_{g,h}` of (20). -/
def rightTranslations (e : g*h = l) : ZC h ⥤ B g l where
  obj := γ.rightTensorBimodule e
  map {Z W} f := {
    hom := {
      app X := (Q l).homMk (X.obj ◁ f.hom.f)
      naturality _ _ p := (Q l).hom_ext (whisker_exchange p.hom f.hom.f).symm }
    left A X := (Q l).hom_ext (associator_inv_naturality_right _ _ f.hom.f).symm
    right A X := by
      apply (Q l).hom_ext
      change (γ.rightComparison Z.obj A.unmop X.obj).hom ≫ (X.obj ⊗ A.unmop.obj) ◁ f.hom.f =
        (X.obj ◁ f.hom.f) ▷ A.unmop.obj ≫ (γ.rightComparison W.obj A.unmop X.obj).hom
      rw [rightComparison_hom, rightComparison_hom, associator_naturality_middle_assoc,
        ← whiskerLeft_comp_assoc]
      erw [f.hom.comm A.unmop, whiskerLeft_comp]
      simp only [Category.assoc]
      erw [associator_inv_naturality_right]
      rfl }
  map_id _ := BimoduleFunctor.Hom.ext (NatTrans.ext
    (funext fun _ => (Q l).hom_ext (whiskerLeft_id ..)))
  map_comp _ _ := BimoduleFunctor.Hom.ext (NatTrans.ext
    (funext fun _ => (Q l).hom_ext (whiskerLeft_comp ..)))

end CatLib.FusionGrading
