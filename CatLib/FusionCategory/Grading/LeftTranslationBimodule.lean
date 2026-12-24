/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:10:29 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralTranslations
public import CatLib.FusionCategory.Grading.LeftTranslationEquivalence
public import CatLib.TensorCategory.Module.OppositeCompositionActions
public import CatLib.TensorCategory.Module.BimoduleInverse

/-!
# Left translations as an equivalence of center bimodules

In (19) postcomposition by a central left translation acts on the left,
and precomposition by one acts on the right. The module comparisons of
`Z ↦ Z ⊗ -` are inverse associators.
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
open BimoduleFunctor
local notation "L" g:max => γ.centralLeftTranslation g
local notation "R₀" g:max => γ.centralRightTranslation g
variable (e : h*g = l)

@[instance_reducible] def leftTranslationsLeft :
    letI := postLeft (M g) (L l)
    (γ.leftTranslations e).LeftLinear K := by
  letI := postLeft (M g) (L l)
  refine ModuleLineator.ofTensor _ (fun A Z =>
    (γ.leftTensorCompose (one_mul h) e e (one_mul l) (γ.centerPiece.obj A) Z).symm) ?_ ?_ ?_
  · intro A A' f Z
    exact BimoduleFunctor.hom_ext fun X =>
      (Q l).hom_ext (associator_inv_naturality_left f.f.hom Z.obj.1 X.obj)
  · intro A Z W f
    exact BimoduleFunctor.hom_ext fun X =>
      (Q l).hom_ext (associator_inv_naturality_middle A.1.obj f.hom.f X.obj)
  · intro A B' Z
    apply BimoduleFunctor.hom_ext
    intro X
    apply (Q l).hom_ext
    change (𝟙 _ ≫ (α_ A.1.obj B'.1.obj (Z.obj.1 ⊗ X.obj)).inv) ≫ (α_ _ _ _).inv =
      A.1.obj ◁ (α_ B'.1.obj Z.obj.1 X.obj).inv ≫ (α_ _ _ _).inv ≫
        (α_ A.1.obj B'.1.obj Z.obj.1).inv ▷ X.obj
    monoidal

@[instance_reducible] def leftTranslationsRight :
    letI := preRight (M l) (L g)
    (γ.leftTranslations e).LeftLinear (K)ᴹᵒᵖ := by
  letI := preRight (M l) (L g)
  refine ModuleLineator.ofTensor _ (fun A Z =>
    (γ.leftTensorCompose (mul_one h) (one_mul g) e e Z (γ.centerPiece.obj A.unmop)).symm) ?_ ?_ ?_
  · intro A A' f Z
    exact BimoduleFunctor.hom_ext fun X =>
      (Q l).hom_ext (associator_inv_naturality_middle Z.obj.1 f.unmop.f.hom X.obj)
  · intro A Z W f
    exact BimoduleFunctor.hom_ext fun X =>
      (Q l).hom_ext (associator_inv_naturality_left f.hom.f A.unmop.1.obj X.obj)
  · intro A B' Z
    apply BimoduleFunctor.hom_ext
    intro X
    apply (Q l).hom_ext
    change ((𝟙 _ ≫ 𝟙 _) ≫ Z.obj.1 ◁ (α_ B'.unmop.1.obj A.unmop.1.obj X.obj).inv) ≫
      (α_ Z.obj.1 (B'.unmop.1.obj ⊗ A.unmop.1.obj) X.obj).inv =
      (α_ Z.obj.1 B'.unmop.1.obj (A.unmop.1.obj ⊗ X.obj)).inv ≫ (α_ _ _ _).inv ≫
        (α_ Z.obj.1 B'.unmop.1.obj A.unmop.1.obj).hom ▷ X.obj
    monoidal

/-- The left translation functor respects the two actions of the center. -/
def leftTranslationsBimodule :
    letI := postLeft (M g) (L l)
    letI := preRight (M l) (L g)
    letI := postPre (L l) (L g)
    BimoduleFunctor K K (ZC h) (B g l) := by
  letI := postLeft (M g) (L l)
  letI := preRight (M l) (L g)
  letI := postPre (L l) (L g)
  refine {
    toFunctor := γ.leftTranslations e
    linear := γ.leftTranslationsLeft e
    rightLinear := γ.leftTranslationsRight e
    interchange := ?_ }
  intro A Z B'
  apply BimoduleFunctor.hom_ext
  intro X
  apply (Q l).hom_ext
  change 𝟙 _ ≫ (α_ A.1.obj Z.obj.1 (B'.1.obj ⊗ X.obj)).inv ≫
      (α_ (A.1.obj ⊗ Z.obj.1) B'.1.obj X.obj).inv =
    A.1.obj ◁ (α_ Z.obj.1 B'.1.obj X.obj).inv ≫ (α_ _ _ _).inv ≫
      (α_ A.1.obj Z.obj.1 B'.1.obj).inv ▷ X.obj
  monoidal

/-- Gelaki–Naidu–Nikshych, Proposition 3.1, (19), including the two
center actions and the bimodule structure of the inverse. -/
def leftTranslationBimoduleEquivalence (hf : γ.IsFaithful) :
    letI := postLeft (M g) (L l)
    letI := preRight (M l) (L g)
    letI := postPre (L l) (L g)
    BimoduleCategoryEquivalence K K (ZC h) (B g l) := by
  letI := postLeft (M g) (L l)
  letI := preRight (M l) (L g)
  letI := postPre (L l) (L g)
  letI : (γ.leftTranslationsBimodule e).toFunctor.IsEquivalence :=
    γ.leftTranslations_isEquivalence hf e
  exact (γ.leftTranslationsBimodule e).asEquivalence

end CatLib.FusionGrading
