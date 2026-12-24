/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:11:08 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralTranslations
public import CatLib.FusionCategory.Grading.RightTranslationEquivalence
public import CatLib.TensorCategory.Module.BimoduleInverse

/-!
# Right translations as an equivalence of center bimodules

In (20) precomposition by a central right translation acts on the left,
and postcomposition by one acts on the right. The comparisons for
`Z ↦ - ⊗ Z` are associators.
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
variable (e : g*h = l)

@[instance_reducible] def rightTranslationsLeft :
    letI := preAction (M l) (R₀ g)
    (γ.rightTranslations e).LeftLinear K := by
  letI := preAction (M l) (R₀ g)
  refine ModuleLineator.ofTensor _ (fun A Z =>
    γ.rightTensorCompose (mul_one g) (one_mul h) e e (γ.centerPiece.obj A) Z) ?_ ?_ ?_
  · intro A A' f Z
    exact BimoduleFunctor.hom_ext fun X =>
      (Q l).hom_ext (associator_naturality_middle X.obj f.f.hom Z.obj.1)
  · intro A Z W f
    exact BimoduleFunctor.hom_ext fun X =>
      (Q l).hom_ext (associator_naturality_right X.obj A.1.obj f.hom.f)
  · intro A B' Z
    apply BimoduleFunctor.hom_ext
    intro X
    apply (Q l).hom_ext
    change (𝟙 _ ≫ (α_ X.obj A.1.obj B'.1.obj).hom ▷ Z.obj.1) ≫ (α_ _ _ _).hom =
      (α_ (X.obj ⊗ A.1.obj) B'.1.obj Z.obj.1).hom ≫ (α_ _ _ _).hom ≫
        X.obj ◁ (α_ A.1.obj B'.1.obj Z.obj.1).inv
    monoidal

@[instance_reducible] def rightTranslationsRight :
    letI := postAction (M g) (R₀ l)
    (γ.rightTranslations e).LeftLinear (K)ᴹᵒᵖ := by
  letI := postAction (M g) (R₀ l)
  refine ModuleLineator.ofTensor _ (fun A Z =>
    γ.rightTensorCompose e (mul_one h) (mul_one l) e Z (γ.centerPiece.obj A.unmop)) ?_ ?_ ?_
  · intro A A' f Z
    exact BimoduleFunctor.hom_ext fun X =>
      (Q l).hom_ext (associator_naturality_right X.obj Z.obj.1 f.unmop.f.hom)
  · intro A Z W f
    exact BimoduleFunctor.hom_ext fun X =>
      (Q l).hom_ext (associator_naturality_middle X.obj f.hom.f A.unmop.1.obj)
  · intro A B' Z
    apply BimoduleFunctor.hom_ext
    intro X
    apply (Q l).hom_ext
    change (𝟙 _ ≫ (α_ (X.obj ⊗ Z.obj.1) B'.unmop.1.obj A.unmop.1.obj).hom) ≫
      (α_ X.obj Z.obj.1 (B'.unmop.1.obj ⊗ A.unmop.1.obj)).hom =
      (α_ X.obj Z.obj.1 B'.unmop.1.obj).hom ▷ A.unmop.1.obj ≫ (α_ _ _ _).hom ≫
        X.obj ◁ (α_ Z.obj.1 B'.unmop.1.obj A.unmop.1.obj).hom
    monoidal

/-- The two module comparisons for right tensoring satisfy interchange. -/
def rightTranslationsBimodule :
    letI := preAction (M l) (R₀ g)
    letI := postAction (M g) (R₀ l)
    letI := prePost (R₀ g) (R₀ l)
    BimoduleFunctor K K (ZC h) (B g l) := by
  letI := preAction (M l) (R₀ g)
  letI := postAction (M g) (R₀ l)
  letI := prePost (R₀ g) (R₀ l)
  refine {
    toFunctor := γ.rightTranslations e
    linear := γ.rightTranslationsLeft e
    rightLinear := γ.rightTranslationsRight e
    interchange := ?_ }
  intro A Z B'
  apply BimoduleFunctor.hom_ext
  intro X
  apply (Q l).hom_ext
  change 𝟙 _ ≫ (α_ X.obj A.1.obj Z.obj.1).hom ▷ B'.1.obj ≫
      (α_ X.obj (A.1.obj ⊗ Z.obj.1) B'.1.obj).hom =
    (α_ (X.obj ⊗ A.1.obj) Z.obj.1 B'.1.obj).hom ≫ (α_ _ _ _).hom ≫
      X.obj ◁ (α_ A.1.obj Z.obj.1 B'.1.obj).inv
  monoidal

/-- Gelaki–Naidu–Nikshych, Proposition 3.1, (20), with both center actions. -/
def rightTranslationBimoduleEquivalence [CharZero k] (hf : γ.IsFaithful) :
    letI := preAction (M l) (R₀ g)
    letI := postAction (M g) (R₀ l)
    letI := prePost (R₀ g) (R₀ l)
    BimoduleCategoryEquivalence K K (ZC h) (B g l) := by
  letI := preAction (M l) (R₀ g)
  letI := postAction (M g) (R₀ l)
  letI := prePost (R₀ g) (R₀ l)
  letI : (γ.rightTranslationsBimodule e).toFunctor.IsEquivalence :=
    γ.rightTranslations_isEquivalence hf e
  exact (γ.rightTranslationsBimodule e).asEquivalence

end CatLib.FusionGrading
