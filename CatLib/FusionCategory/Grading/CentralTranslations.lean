/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:09:32 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PieceBimodule
public import CatLib.TensorCategory.Module.CompositionActions

/-!
# Tensor functors from the neutral center to bimodule endofunctors

The central left and right translations on each homogeneous component
are monoidal, with opposite conventions for composition.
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

/-- The neutral center acts on the left, in functional order. -/
def centralLeftTranslation (g : G) : K ⥤ (B g g)ᴹᵒᵖ :=
  γ.centerPiece ⋙ γ.leftTranslations (one_mul g) ⋙ mopFunctor _

/-- The neutral center acts on the right, in diagrammatic order. -/
def centralRightTranslation (g : G) : K ⥤ B g g :=
  γ.centerPiece ⋙ γ.rightTranslations (mul_one g)

local notation "L" g:max => γ.centralLeftTranslation g
local notation "R₀" g:max => γ.centralRightTranslation g

theorem center_end_ext {F G : (B g g)ᴹᵒᵖ} {f p : F ⟶ G}
    (q : ∀ X, (f.unmop.hom.app X).hom = (p.unmop.hom.app X).hom) : f = p :=
  congrArg Quiver.Hom.mop (hom_ext fun X => (Q g).hom_ext (q X))

instance centralLeftMonoidal (g : G) : (L g).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := (γ.leftTensorUnit g).symm.mop
    μIso := fun A B' => (γ.leftTensorCompose (one_mul (1 : G)) (one_mul g) (one_mul g)
      (one_mul g) (γ.centerPiece.obj A) (γ.centerPiece.obj B')).symm.mop
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro A A' f B'
    apply γ.center_end_ext
    intro X
    exact associator_inv_naturality_left f.f.hom B'.1.obj X.obj
  · intro A A' B' f
    apply γ.center_end_ext
    intro X
    exact associator_inv_naturality_middle B'.1.obj f.f.hom X.obj
  · intro A B' E
    apply γ.center_end_ext
    intro X
    change (α_ A.1.obj B'.1.obj (E.1.obj ⊗ X.obj)).inv ≫ (α_ _ _ _).inv ≫
      (α_ A.1.obj B'.1.obj E.1.obj).hom ▷ X.obj =
        𝟙 _ ≫ A.1.obj ◁ (α_ B'.1.obj E.1.obj X.obj).inv ≫ (α_ _ _ _).inv
    monoidal
  · intro A
    apply γ.center_end_ext
    intro X
    change 𝟙 _ = (λ_ (A.1.obj ⊗ X.obj)).inv ≫ (α_ _ _ _).inv ≫ (λ_ A.1.obj).hom ▷ X.obj
    monoidal
  · intro A
    apply γ.center_end_ext
    intro X
    change 𝟙 _ = A.1.obj ◁ (λ_ X.obj).inv ≫ (α_ _ _ _).inv ≫ (ρ_ A.1.obj).hom ▷ X.obj
    monoidal

instance centralRightMonoidal (g : G) : (R₀ g).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := (γ.rightTensorUnit g).symm
    μIso := fun A B' => γ.rightTensorCompose (mul_one g) (one_mul (1 : G)) (mul_one g)
      (mul_one g) (γ.centerPiece.obj A) (γ.centerPiece.obj B')
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro A A' f B'
    exact hom_ext fun X => (Q g).hom_ext (associator_naturality_middle X.obj f.f.hom B'.1.obj)
  · intro A A' B' f
    exact hom_ext fun X => (Q g).hom_ext (associator_naturality_right X.obj B'.1.obj f.f.hom)
  · intro A B' E
    apply BimoduleFunctor.hom_ext
    intro X
    apply (Q g).hom_ext
    change (α_ X.obj A.1.obj B'.1.obj).hom ▷ E.1.obj ≫ (α_ _ _ _).hom ≫
      X.obj ◁ (α_ A.1.obj B'.1.obj E.1.obj).hom =
        𝟙 _ ≫ (α_ (X.obj ⊗ A.1.obj) B'.1.obj E.1.obj).hom ≫ (α_ _ _ _).hom
    monoidal
  · intro A
    apply BimoduleFunctor.hom_ext
    intro X
    apply (Q g).hom_ext
    change 𝟙 _ = (ρ_ X.obj).inv ▷ A.1.obj ≫ (α_ _ _ _).hom ≫ X.obj ◁ (λ_ A.1.obj).hom
    monoidal
  · intro A
    apply BimoduleFunctor.hom_ext
    intro X
    apply (Q g).hom_ext
    change 𝟙 _ = (ρ_ (X.obj ⊗ A.1.obj)).inv ≫ (α_ _ _ _).hom ≫ X.obj ◁ (ρ_ A.1.obj).hom
    monoidal

end CatLib.FusionGrading
