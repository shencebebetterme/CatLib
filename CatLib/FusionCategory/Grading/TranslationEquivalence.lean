/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:51:46 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TranslationComposition
public import CatLib.CategoryTheory.RetractImage

/-!
# Right module functors between homogeneous components

A split coevaluation in the neutral component retracts any right module
functor `F` onto a summand of tensoring by `F(X) ⊗ Xᘁ` for a simple `X`
in its source. Splitting the corresponding coefficient gives the
equivalence (21) in Gelaki–Naidu–Nikshych, Proposition 3.1.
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
open ModuleFunctor

/-- Any functor is a summand of its composite with translation by a
product whose unit summand has been chosen. -/
def translationRetract (F : H g l) (Z : D) (r : Retract (𝟙_ D) Z) :
    Retract F (((γ.componentTranslations (one_mul g)).obj Z).comp F) :=
  (Retract.ofIso (idComp F).symm).trans
    (((Retract.ofIso (γ.translationUnit g).symm).trans
      (r.map (γ.componentTranslations (one_mul g)))).map (postcompose F (M g)))

/-- Expand the identity of the source as a retract of tensoring by
`X ⊗ Xᘁ`, then pass `Xᘁ` through the module comparison. -/
theorem translation_summand (e : h*g = l) (F : H g l) (X : M g) [Simple X.obj] :
    ∃ W : M h, Nonempty (Retract F ((γ.componentTranslations e).obj W)) := by
  let Y : M (g⁻¹) := ⟨X.objᘁ,γ.rightDual_support X.property⟩
  let Z : D := ⟨X.obj ⊗ Y.obj, by simpa using γ.tensor_support X.property Y.property⟩
  let r := unitRetract k X.obj
  let p : Retract (𝟙_ D) Z :=
    ⟨(Q 1).homMk r.i, (Q 1).homMk r.r, (Q 1).hom_ext r.retract⟩
  have w : l*g⁻¹ = h := by rw [← e, mul_inv_cancel_right]
  let W : M h := ⟨(F.toFunctor.obj X).obj ⊗ Y.obj, w ▸
    γ.tensor_support (F.toFunctor.obj X).property Y.property⟩
  let a := γ.translationAssoc (mul_inv_cancel g) (inv_mul_cancel g)
    (one_mul g) (mul_one g) X Y
  let b := γ.translationAssoc w (inv_mul_cancel g) e (mul_one l) (F.toFunctor.obj X) Y
  let J := (γ.componentTranslations (inv_mul_cancel g)).obj Y
  let K := (γ.componentTranslations (mul_one g)).obj X
  let u : ((γ.componentTranslations (one_mul g)).obj Z).comp F ≅
      (γ.componentTranslations e).obj W :=
    (postcompose F (M g)).mapIso a ≪≫ compAssoc J K F ≪≫
      (precompose J (M l)).mapIso (γ.translationEvaluation F X).symm ≪≫ b.symm
  exact ⟨W,⟨(γ.translationRetract F Z p).trans (Retract.ofIso u)⟩⟩

variable (hf : γ.IsFaithful) (e : h*g = l)

include hf in
theorem componentTranslations_isEquivalence : (γ.componentTranslations e).IsEquivalence := by
  let ff := γ.componentTranslationsFullyFaithful hf e
  let := ff.full
  let := ff.faithful
  obtain ⟨i,hi⟩ := hf g
  let X : M g := ⟨i.rep,(γ.component_simple_rep _ i).mpr hi⟩
  let : Simple X.obj := inferInstanceAs (Simple i.rep)
  let : (γ.componentTranslations e).EssSurj := ⟨fun F => by
    obtain ⟨W,⟨r⟩⟩ := γ.translation_summand e F X
    exact mem_essImage_of_retract ff r⟩
  exact {}

/-- Gelaki–Naidu–Nikshych, (21), with `l = hg`. Right module functors
are written as left module functors over the monoidal opposite. -/
def translationEquivalence : M h ≌ H g l :=
  let := γ.componentTranslations_isEquivalence hf e
  (γ.componentTranslations e).asEquivalence

end CatLib.FusionGrading
