/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:03:11 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RightTranslations
public import CatLib.FusionCategory.Center.SupportedAction

/-!
# Multiplication and translation of homogeneous relative central objects

The ambient associator identifies multiplication of relative central
objects with composition of their left and right translations. All
comparisons are isomorphisms of bimodule functors.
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

/-- The inclusion of the ordinary center as the neutral piece. -/
def centerPiece : K ⥤ ZC (1 : G) where
  obj Z := ⟨(I).obj Z, Z.1.property⟩
  map f := (S (1 : G)).homMk ((I).map f)

instance : γ.centerPiece.IsEquivalence := by
  let v := RelativeCenter.ofSubcategoryFullyFaithful (P)
  let a : γ.centerPiece.FullyFaithful := {
    preimage f := v.preimage f.hom
    preimage_map f := v.preimage_map f
    map_preimage f := (S 1).hom_ext (v.map_preimage _) }
  let := a.full
  let := a.faithful
  let : γ.centerPiece.EssSurj := ⟨fun Y =>
    ⟨RelativeCenter.inSubcategory Y.obj Y.property,⟨(S 1).isoMk (Iso.refl _)⟩⟩⟩
  exact {}

/-- Multiplication, retaining an explicit target degree. -/
def pieceProduct (e : g*h = l) (Z : ZC g) (W : ZC h) : ZC l :=
  ⟨Z.obj ⊗ W.obj, e ▸ γ.tensor_support (g := g) (h := h) Z.property W.property⟩

open RelativeHalfBraiding

/-- Left tensoring by a product is the composite in functional order. -/
def leftTensorCompose {a b c ab bc t : G} (p : a*b = ab) (q : b*c = bc)
    (r : ab*c = t) (s : a*bc = t) (Z : ZC a) (W : ZC b) :
    γ.leftTensorBimodule r (γ.pieceProduct p Z W) ≅
      (γ.leftTensorBimodule q W).comp (γ.leftTensorBimodule s Z) := by
  refine BimoduleFunctor.isoMk (NatIso.ofComponents
    (fun X => (Q t).isoMk (α_ Z.obj.1 W.obj.1 X.obj))
    (fun f => (Q t).hom_ext (associator_naturality_right _ _ f.hom))) ?_ ?_
  · intro A X
    apply (Q t).hom_ext
    change move (crossProduct (Z.obj.2.β A) (W.obj.2.β A)).inv X.obj ≫
        (α_ Z.obj.1 W.obj.1 (A.obj ⊗ X.obj)).hom =
      A.obj ◁ (α_ Z.obj.1 W.obj.1 X.obj).hom ≫
        move (Z.obj.2.β A).inv (W.obj.1 ⊗ X.obj) ≫ Z.obj.1 ◁ move (W.obj.2.β A).inv X.obj
    simp only [move, crossProduct, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    monoidal
  · intro A X
    exact (Q t).hom_ext (pentagon Z.obj.1 W.obj.1 X.obj A.unmop.obj).symm

/-- Right tensoring by a product is the composite in diagrammatic order. -/
def rightTensorCompose {a b c ab bc t : G} (p : a*b = ab) (q : b*c = bc)
    (r : ab*c = t) (s : a*bc = t) (Z : ZC b) (W : ZC c) :
    (γ.rightTensorBimodule p Z).comp (γ.rightTensorBimodule r W) ≅
      γ.rightTensorBimodule s (γ.pieceProduct q Z W) := by
  refine BimoduleFunctor.isoMk (NatIso.ofComponents
    (fun X => (Q t).isoMk (α_ X.obj Z.obj.1 W.obj.1))
    (fun f => (Q t).hom_ext (associator_naturality_left f.hom _ _))) ?_ ?_
  · intro A X
    apply (Q t).hom_ext
    change ((α_ A.obj (X.obj ⊗ Z.obj.1) W.obj.1).inv ≫ (α_ A.obj X.obj Z.obj.1).inv ▷ W.obj.1) ≫
        (α_ (A.obj ⊗ X.obj) Z.obj.1 W.obj.1).hom =
      A.obj ◁ (α_ X.obj Z.obj.1 W.obj.1).hom ≫ (α_ A.obj X.obj (Z.obj.1 ⊗ W.obj.1)).inv
    monoidal
  · intro A X
    apply (Q t).hom_ext
    change ((γ.rightComparison W.obj A.unmop (X.obj ⊗ Z.obj.1)).hom ≫
        (γ.rightComparison Z.obj A.unmop X.obj).hom ▷ W.obj.1) ≫
        (α_ (X.obj ⊗ A.unmop.obj) Z.obj.1 W.obj.1).hom =
      (α_ X.obj Z.obj.1 W.obj.1).hom ▷ A.unmop.obj ≫
        (γ.rightComparison (Z.obj ⊗ W.obj) A.unmop X.obj).hom
    simp only [rightComparison_hom]
    change _ = _ ≫ (α_ X.obj (Z.obj.1 ⊗ W.obj.1) A.unmop.obj).hom ≫
      X.obj ◁ (crossProduct (Z.obj.2.β A.unmop) (W.obj.2.β A.unmop)).hom ≫
        (α_ X.obj A.unmop.obj (Z.obj.1 ⊗ W.obj.1)).inv
    simp only [crossProduct, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    monoidal

/-- Left tensoring by the unit. -/
def leftTensorUnit (g : G) :
    γ.leftTensorBimodule (one_mul g) (γ.centerPiece.obj (𝟙_ K)) ≅ BimoduleFunctor.id D D (M g) := by
  refine BimoduleFunctor.isoMk (NatIso.ofComponents (fun X => (Q g).isoMk (λ_ X.obj))
    (fun f => (Q g).hom_ext (leftUnitor_naturality f.hom))) ?_ ?_
  · intro A X
    apply (Q g).hom_ext
    change move ((ρ_ A.obj).hom ≫ (λ_ A.obj).inv) X.obj ≫ (λ_ (A.obj ⊗ X.obj)).hom =
      A.obj ◁ (λ_ X.obj).hom ≫ 𝟙 _
    unfold move
    monoidal
  · exact (γ.translationUnit g).hom.comm

/-- Right tensoring by the unit. -/
def rightTensorUnit (g : G) :
    γ.rightTensorBimodule (mul_one g) (γ.centerPiece.obj (𝟙_ K)) ≅ BimoduleFunctor.id D D (M g) := by
  refine BimoduleFunctor.isoMk (NatIso.ofComponents (fun X => (Q g).isoMk (ρ_ X.obj))
    (fun f => (Q g).hom_ext (rightUnitor_naturality f.hom))) ?_ ?_
  · intro A X
    apply (Q g).hom_ext
    change (α_ A.obj X.obj (𝟙_ C)).inv ≫ (ρ_ (A.obj ⊗ X.obj)).hom =
      A.obj ◁ (ρ_ X.obj).hom ≫ 𝟙 _
    monoidal
  · intro A X
    apply (Q g).hom_ext
    change ((α_ X.obj (𝟙_ C) A.unmop.obj).hom ≫
        X.obj ◁ ((λ_ A.unmop.obj).hom ≫ (ρ_ A.unmop.obj).inv) ≫
        (α_ X.obj A.unmop.obj (𝟙_ C)).inv) ≫ (ρ_ (X.obj ⊗ A.unmop.obj)).hom =
      (ρ_ X.obj).hom ▷ A.unmop.obj ≫ 𝟙 _
    monoidal

end CatLib.FusionGrading
