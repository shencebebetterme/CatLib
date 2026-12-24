/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:04:20 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeProducts

/-!
# The center acts on each relative piece

Left and right multiplication by central objects of the neutral
component preserve degrees. All structure maps are the original ones
in the relative center.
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
local notation "K" => Center (γ.Component 1)
local notation "I" => RelativeCenter.ofSubcategory (γ.component k C 1)
set_option maxHeartbeats 800000

open MonoidalLeftAction in
instance pieceLeft (h : G) : MonoidalLeftAction K (ZC h) where
  actionObj A Z := γ.pieceProduct (one_mul h) (γ.centerPiece.obj A) Z
  actionHomLeft f Z := (S h).homMk ((I).map f ▷ Z.obj)
  actionHomRight A {_ _} f := (S h).homMk ((I).obj A ◁ f.hom)
  actionHom f p := (S h).homMk ((I).map f ⊗ₘ p.hom)
  actionAssocIso A B' Z := (S h).isoMk (α_ ((I).obj A) ((I).obj B') Z.obj)
  actionUnitIso Z := (S h).isoMk (λ_ Z.obj)
  actionHom_def f p := (S h).hom_ext (actionHom_def ((I).map f) p.hom)
  actionHomRight_id A Z := (S h).hom_ext (actionHomRight_id ((I).obj A) Z.obj)
  id_actionHomLeft A Z := (S h).hom_ext (id_actionHomLeft ((I).obj A) Z.obj)
  actionHom_comp f p v w := (S h).hom_ext (actionHom_comp ((I).map f) ((I).map p) v.hom w.hom)
  actionAssocIso_hom_naturality f v w := by
    apply (S h).hom_ext
    have t := actionAssocIso_hom_naturality ((I).map f) ((I).map v) w.hom
    rw [MonoidalCategory.tensorHom_def f v]
    exact t
  actionUnitIso_hom_naturality f := (S h).hom_ext (actionUnitIso_hom_naturality (C := R) f.hom)
  whiskerLeft_actionHomLeft A {_ _} f Z :=
    (S h).hom_ext (whiskerLeft_actionHomLeft ((I).obj A) ((I).map f) Z.obj)
  whiskerRight_actionHomLeft A f Z :=
    (S h).hom_ext (whiskerRight_actionHomLeft ((I).obj A) ((I).map f) Z.obj)
  associator_actionHom A B' E Z :=
    (S h).hom_ext (associator_actionHom ((I).obj A) ((I).obj B') ((I).obj E) Z.obj)
  leftUnitor_actionHom A Z := (S h).hom_ext (leftUnitor_actionHom ((I).obj A) Z.obj)
  rightUnitor_actionHom A Z := (S h).hom_ext (rightUnitor_actionHom ((I).obj A) Z.obj)

open MonoidalRightAction in
instance pieceRight (h : G) : MonoidalRightAction K (ZC h) where
  actionObj Z A := γ.pieceProduct (mul_one h) Z (γ.centerPiece.obj A)
  actionHomLeft f A := (S h).homMk (f.hom ▷ (I).obj A)
  actionHomRight Z {_ _} f := (S h).homMk (Z.obj ◁ (I).map f)
  actionHom f p := (S h).homMk (f.hom ⊗ₘ (I).map p)
  actionAssocIso Z A B' := (S h).isoMk (α_ Z.obj ((I).obj A) ((I).obj B')).symm
  actionUnitIso Z := (S h).isoMk (ρ_ Z.obj)
  actionHom_def f p := (S h).hom_ext (MonoidalRightAction.actionHom_def f.hom ((I).map p))
  actionHomRight_id A Z := (S h).hom_ext (MonoidalRightAction.actionHomRight_id ((I).obj A) Z.obj)
  id_actionHomLeft A Z := (S h).hom_ext (MonoidalRightAction.id_actionHomLeft ((I).obj A) Z.obj)
  actionHom_comp f p v w := (S h).hom_ext (MonoidalRightAction.actionHom_comp f.hom p.hom
    ((I).map v) ((I).map w))
  actionAssocIso_hom_naturality f v w := by
    apply (S h).hom_ext
    have t := MonoidalRightAction.actionAssocIso_hom_naturality f.hom ((I).map v) ((I).map w)
    rw [MonoidalCategory.tensorHom_def v w]
    exact t
  actionUnitIso_hom_naturality f :=
    (S h).hom_ext (MonoidalRightAction.actionUnitIso_hom_naturality (C := R) f.hom)
  actionHomRight_whiskerRight f A Z :=
    (S h).hom_ext (actionHomRight_whiskerRight ((I).map f) ((I).obj A) Z.obj)
  whiskerRight_actionHomLeft A {_ _} f Z :=
    (S h).hom_ext (MonoidalRightAction.whiskerRight_actionHomLeft ((I).obj A) ((I).map f) Z.obj)
  actionHom_associator A B' E Z :=
    (S h).hom_ext (actionHom_associator ((I).obj A) ((I).obj B') ((I).obj E) Z.obj)
  actionHom_leftUnitor A Z := (S h).hom_ext (actionHom_leftUnitor ((I).obj A) Z.obj)
  actionHom_rightUnitor A Z := (S h).hom_ext (actionHom_rightUnitor ((I).obj A) Z.obj)

/-- Tensoring on the right commutes with the left action. -/
@[instance_reducible] def pieceInterchange (h : G) (A : K) :
    (MonoidalRightAction.actionRight (ZC h) A).LeftLinear K := by
  refine ModuleLineator.ofTensor _ (fun W Z => (S h).isoMk (α_ ((I).obj W) Z.obj ((I).obj A)).symm)
    ?_ ?_ ?_
  · intro X Y f Z
    exact (S h).hom_ext (associator_inv_naturality_left ((I).map f) _ _)
  · intro X Z W f
    exact (S h).hom_ext (associator_inv_naturality_middle _ f.hom _)
  · intro X Y Z
    apply (S h).hom_ext
    exact pentagon_inv.symm

instance pieceBimodule (h : G) : BimoduleCategory K K (ZC h) where
  translation := γ.pieceInterchange h
  naturality f X Z := (S h).hom_ext (BimoduleCategory.regular.naturality ((I).map f) ((I).obj X) Z.obj)
  tensor X Z Y W := (S h).hom_ext
    (BimoduleCategory.regular.tensor ((I).obj X) Z.obj ((I).obj Y) ((I).obj W))
  unit X Z := (S h).hom_ext (BimoduleCategory.regular.unit ((I).obj X) Z.obj)

end CatLib.FusionGrading
