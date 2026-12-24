/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:01:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TranslationSquares
public import CatLib.FusionCategory.Grading.LeftTranslationEquivalence
public import CatLib.FusionCategory.Grading.RelativeDegrees

/-!
# Right translation and conjugation of degrees

The translation of the relative center carries a piece to the conjugate
piece. Its defining exchange identifies left tensoring by the translate
with right tensoring by the original object, as in (20) and (22).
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
open CategoricalGroupAction

/-- The component of translation in (22). -/
def pieceAction (g h : G) : ZC h ⥤ ZC (g*h*g⁻¹) where
  obj Z := ⟨(T g).obj Z.obj, s.translate g (Y := Z.obj) Z.property⟩
  map f := (S _).homMk ((T g).map f.hom)
  map_id _ := (S _).hom_ext ((T g).map_id _)
  map_comp _ _ := (S _).hom_ext ((T g).map_comp _ _)

instance (g h : G) : (s.pieceAction g h).IsEquivalence := by
  let a : (s.pieceAction g h).FullyFaithful := {
    preimage f := (S _).homMk ((T g).preimage f.hom)
    preimage_map f := (S _).hom_ext ((T g).preimage_map f.hom)
    map_preimage f := (S _).hom_ext ((T g).map_preimage f.hom) }
  let := a.full
  let := a.faithful
  let : (s.pieceAction g h).EssSurj := ⟨fun Y => by
    have p : (S h) ((T (g⁻¹)).obj Y.obj) := by
      have u := s.translate g⁻¹ (Y := Y.obj) (h := g*h*g⁻¹) Y.property
      rw [show g⁻¹*(g*h*g⁻¹)*(g⁻¹)⁻¹ = h by group] at u
      exact u
    exact ⟨⟨_,p⟩,⟨(S _).isoMk ((equivalence R g).counitIso.app Y.obj)⟩⟩⟩
  exact {}

theorem conjugate_product (e : g*h = l) : g*h*g⁻¹*g = l := by
  rw [inv_mul_cancel_right,e]

/-- The crossing (24) identifies the two bimodule functors, in the
direction supplied by the half-braiding of a central generator. -/
def pieceComparison (e : g*h = l) (Y : ZC h) :
    (γ.leftTranslations (conjugate_product e)).obj ((s.pieceAction g h).obj Y) ≅
      (γ.rightTranslations e).obj Y := by
  refine BimoduleFunctor.isoMk (NatIso.ofComponents
    (fun X => (Q l).isoMk (s.test X.property Y.obj))
    (fun {X X'} f => (Q l).hom_ext (s.test_left X.property X'.property f.hom Y.obj))) ?_ ?_
  · intro A X
    exact (Q l).hom_ext (s.test_left_action X Y.obj A)
  · intro A X
    exact (Q l).hom_ext (s.test_right_action X Y.obj A.unmop)

/-- The comparison between (19) and (20) is natural in the relative central object. -/
def pieceComparisonIso (e : g*h = l) :
    s.pieceAction g h ⋙ γ.leftTranslations (conjugate_product e) ≅ γ.rightTranslations e :=
  NatIso.ofComponents (s.pieceComparison e) (fun f => BimoduleFunctor.Hom.ext
    (NatTrans.ext (funext fun X => (Q l).hom_ext (s.test_natural X.property f.hom))))

end RelativeTranslation

variable [CharZero k] (hf : γ.IsFaithful) (e : g*h = l)

include hf in
theorem rightTranslations_isEquivalence : (γ.rightTranslations e).IsEquivalence := by
  let := γ.relativeAction hf
  let s := γ.relativeTranslation hf
  let := γ.leftTranslations_isEquivalence hf (RelativeTranslation.conjugate_product e)
  exact Functor.isEquivalence_of_iso (s.pieceComparisonIso e)

/-- Gelaki–Naidu–Nikshych, (20), for the actual functor of tensoring on the right. -/
def rightTranslationEquivalence : ZC h ≌ B g l :=
  let := γ.rightTranslations_isEquivalence hf e
  (γ.rightTranslations e).asEquivalence

end CatLib.FusionGrading
