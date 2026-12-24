/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:00:02 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeTests
public import CatLib.FusionCategory.Grading.RightTranslations

/-!
# Crossing a homogeneous object intertwines both neutral actions

The two squares for (24) extend the two partial hexagons of the
ordinary center along retracts. Here the homogeneous object need not
come with a half-braiding.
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
namespace RelativeTranslation
variable {γ} {hf : γ.IsFaithful} [CharZero k]
    [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
    (s : γ.RelativeTranslation hf)
local notation "T" g:max => CategoricalGroupAction.act R g
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))

omit [IsAlgClosed k] [Fintype (SimpleClass C)] [CharZero k] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
theorem center_left (Z : Center C) (A X : C) :
    TensorLineator.move (Z.2.β A).inv X ≫ (Z.2.β (A ⊗ X)).hom = A ◁ (Z.2.β X).hom ≫ (α_ A X Z.1).inv := by
  rw [TensorLineator.move, Z.2.monoidal]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]

omit [CharZero k] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
theorem center_right (Z : Center C) (X : C) (A : D) :
    (α_ Z.1 X A.obj).hom ≫ (Z.2.β (X ⊗ A.obj)).hom =
      (Z.2.β X).hom ▷ A.obj ≫ (γ.rightComparison ((J).obj Z) A X).hom := by
  rw [Z.2.monoidal, Iso.hom_inv_id_assoc]
  rfl

theorem test_left_action (X : M g) (Y : R) (A : D) :
    TensorLineator.move (((T g).obj Y).2.β A).inv X.obj ≫ (s.test (A ⊙ₗ X).property Y).hom =
      A.obj ◁ (s.test X.property Y).hom ≫ (α_ A.obj X.obj Y.1).inv := by
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts Y
  let a := (T g).map r.i ≫ (s.u g Z).hom
  have shift : TensorLineator.move (((T g).obj Y).2.β A).inv X.obj ≫ a.f ▷ (A.obj ⊗ X.obj) =
      A.obj ◁ a.f ▷ X.obj ≫ TensorLineator.move (Z.2.β A.obj).inv X.obj := by
    symm
    apply (move_middle_iff _ _ a.f X.obj).mpr
    exact congrArg (· ▷ X.obj) ((inverse_square (((T g).obj Y).2.β A) (Z.2.β A.obj)
      (a.f ▷ A.obj) (A.obj ◁ a.f)).mp (a.comm A)).symm
  apply (cancel_mono (r.map ((U) ⋙ tensorLeft (A.obj ⊗ X.obj))).i).mp
  change (_ ≫ _) ≫ (A.obj ⊗ X.obj) ◁ r.i.f = (_ ≫ _) ≫ (A.obj ⊗ X.obj) ◁ r.i.f
  erw [Category.assoc, s.test_inclusion, ← Category.assoc, shift, Category.assoc, center_left,
    Category.assoc, ← associator_inv_naturality_right,
    ← whiskerLeft_comp_assoc A.obj (s.test X.property Y).hom, s.test_inclusion,
    whiskerLeft_comp, Category.assoc]
  rfl

theorem test_right_action (X : M g) (Y : R) (A : D) :
    (α_ ((T g).obj Y).1 X.obj A.obj).hom ≫ (s.test (X ⊙ᵣ A).property Y).hom =
      (s.test X.property Y).hom ▷ A.obj ≫ (γ.rightComparison Y A X.obj).hom := by
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts Y
  have shift : (γ.rightComparison Y A X.obj).hom ≫ (X.obj ⊗ A.obj) ◁ r.i.f =
      (X.obj ◁ r.i.f) ▷ A.obj ≫ (γ.rightComparison ((J).obj Z) A X.obj).hom := by
    rw [rightComparison_hom, rightComparison_hom, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc]
    erw [r.i.comm A, whiskerLeft_comp]
    simp only [Category.assoc]
    erw [associator_inv_naturality_right]
    rfl
  apply (cancel_mono (r.map ((U) ⋙ tensorLeft (X.obj ⊗ A.obj))).i).mp
  change (_ ≫ _) ≫ (X.obj ⊗ A.obj) ◁ r.i.f = (_ ≫ _) ≫ (X.obj ⊗ A.obj) ◁ r.i.f
  erw [Category.assoc, s.test_inclusion, Category.assoc, shift, ← comp_whiskerRight_assoc,
    s.test_inclusion, comp_whiskerRight _ (Z.2.β X.obj).hom, Category.assoc, ← center_right, associator_naturality_left_assoc]
  rfl

end RelativeTranslation
end CatLib.FusionGrading
