/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:57:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TranslationCoefficient

/-!
# The left translation equivalence for the relative center

Every bimodule functor between two homogeneous components is left
tensoring by a relative central object. The carrier is obtained by
(21), and the half-braiding by descent of the transported left lineator.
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
variable (hf : γ.IsFaithful) (e : h*g = l) (F : BimoduleFunctor (γ.Component 1) (γ.Component 1) (γ.Component g) (γ.Component l))
    (Z : γ.Component h)
    (v : (γ.componentTranslations e).obj Z ≅ F.asRight)
local notation "J" => F.overRight v

/-- The relative central object representing a given bimodule functor. -/
def representingPiece : ZC h := ⟨⟨Z.obj, {
  β A := (γ.actionCoefficient hf e F Z v A).symm
  naturality f := γ.actionCoefficient_natural hf e F Z v f
  monoidal A B' := by
    change Z.obj ◁ 𝟙 (A.obj ⊗ B'.obj) ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 (A.obj ⊗ B'.obj) ▷ Z.obj
    rw [whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.comp_id]
    exact γ.actionCoefficient_tensor hf e F Z v A B' }⟩,Z.property⟩

/-- The original comparison is an isomorphism of bimodule functors. -/
def representingPieceIso :
    (γ.leftTranslations e).obj (γ.representingPiece hf e F Z v) ≅ F := by
  refine Iso.trans ?_ (F.overRightIso v)
  refine BimoduleFunctor.isoMk (Iso.refl (γ.tensorOn e Z)) ?_ ?_
  · intro A X
    apply (Q l).hom_ext
    change move (γ.actionCoefficient hf e F Z v A).hom X.obj ≫ 𝟙 _ =
      A.obj ◁ 𝟙 (Z.obj ⊗ X.obj) ≫ (μₗ (J).toFunctor A X).hom
    erw [Category.comp_id, whiskerLeft_id, Category.id_comp, γ.actionCoefficient_spec hf]
  · intro A X
    apply (Q l).hom_ext
    change (α_ Z.obj X.obj A.unmop.obj).hom ≫ 𝟙 _ =
      𝟙 (Z.obj ⊗ X.obj) ▷ A.unmop.obj ≫ (α_ Z.obj X.obj A.unmop.obj).hom
    rw [Category.comp_id,id_whiskerRight,Category.id_comp]

include hf in
theorem leftTranslations_isEquivalence : (γ.leftTranslations e).IsEquivalence := by
  let ff := γ.leftTranslationsFullyFaithful hf e
  let := ff.full
  let := ff.faithful
  let := γ.componentTranslations_isEquivalence hf e
  let : (γ.leftTranslations e).EssSurj := ⟨fun F => by
    let Z := (γ.componentTranslations e).objPreimage F.asRight
    let v := (γ.componentTranslations e).objObjPreimageIso F.asRight
    exact ⟨γ.representingPiece hf e F Z v,⟨γ.representingPieceIso hf e F Z v⟩⟩⟩
  exact {}

/-- The categorical equivalence (19) in Gelaki–Naidu–Nikshych. -/
def leftTranslationEquivalence : ZC h ≌ B g l :=
  let := γ.leftTranslations_isEquivalence hf e
  (γ.leftTranslations e).asEquivalence

end CatLib.FusionGrading
