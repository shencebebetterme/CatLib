/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:56:55 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeTranslations

/-!
# Extracting a relative half-braiding from a bimodule functor

After identifying a right module functor with tensoring by `Z`, the
interchange equation exhibits the transported left lineator as the
right whiskering of an invertible coefficient. All naturality and
tensor conditions descend to the coefficient.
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

include hf in
theorem isIso_of_component {U V : C} (a : U ⟶ V) (g : G)
    (h : ∀ X : M g, IsIso (a ▷ X.obj)) : IsIso a := by
  let : Mono a := ⟨fun {T} f p q => γ.cancel_component hf g (fun X hx => by
    let := h ⟨X,hx⟩
    apply (cancel_mono (a ▷ X)).mp
    rw [← comp_whiskerRight, ← comp_whiskerRight, q])⟩
  let : Epi a := ⟨fun {T} f p q => γ.cancel_component hf g (fun X hx => by
    let := h ⟨X,hx⟩
    apply (cancel_epi (a ▷ X)).mp
    rw [← comp_whiskerRight, ← comp_whiskerRight, q])⟩
  exact isIso_of_mono_of_epi a

/-- The transported lineator written in the ambient category. -/
def actionComparison (A : D) (X : M g) :
    A.obj ⊗ (Z.obj ⊗ X.obj) ≅ Z.obj ⊗ (A.obj ⊗ X.obj) :=
  (Q l).ι.mapIso (asIso (μₗ (J).toFunctor A X))

include hf in
theorem actionComparison_exists (A : D) :
    ∃ d : A.obj ⊗ Z.obj ≅ Z.obj ⊗ A.obj, ∀ X : M g,
      (γ.actionComparison e F Z v A X).hom = move d.hom X.obj := by
  let t := γ.actionComparison e F Z v A
  obtain ⟨f,p,_⟩ := γ.existsUnique_component_map_on (U := A.obj ⊗ Z.obj)
    (V := Z.obj ⊗ A.obj) hf g (fun X hx => (unmove (t ⟨X,hx⟩)).hom)
    (fun hx hy u => unmove_natural _ _ u
      (congrArg InducedCategory.Hom.hom (μₗ_naturality_right (J).toFunctor A
        ((Q g).homMk (X := ⟨_,hx⟩) (Y := ⟨_,hy⟩) u))))
    (fun X Y hx hy _ => unmove_interchange _ _
      (congrArg InducedCategory.Hom.hom ((J).interchange A ⟨X,hx⟩ ⟨Y,hy⟩)))
  have i : IsIso f := γ.isIso_of_component hf f g (fun X => by
    rw [← p X.obj X.property]
    infer_instance)
  exact ⟨asIso f,fun X => (unmove_iff (t X) f).mp (p X.obj X.property)⟩

/-- The unique comparison on the tensor coefficient. -/
def actionCoefficient (A : D) : A.obj ⊗ Z.obj ≅ Z.obj ⊗ A.obj :=
  (γ.actionComparison_exists hf e F Z v A).choose

theorem actionCoefficient_spec (A : D) (X : M g) :
    (μₗ (J).toFunctor A X).hom = move (γ.actionCoefficient hf e F Z v A).hom X.obj :=
  (γ.actionComparison_exists hf e F Z v A).choose_spec X

local notation "d" => γ.actionCoefficient hf e F Z v

theorem actionCoefficient_natural {A B' : D} (f : A ⟶ B') :
    Z.obj ◁ f.hom ≫ ((d) B').inv = ((d) A).inv ≫ f.hom ▷ Z.obj := by
  symm
  apply (inverse_square ((d) A) ((d) B') _ _).mp
  apply γ.cancel_component hf g
  intro X hx
  let m : M g := ⟨X,hx⟩
  apply (move_left_iff _ _ _ X).mp
  have t := congrArg InducedCategory.Hom.hom (μₗ_naturality_left (J).toFunctor f m)
  change f.hom ▷ (Z.obj ⊗ X) ≫ (μₗ (J).toFunctor B' m).hom =
    (μₗ (J).toFunctor A m).hom ≫ Z.obj ◁ f.hom ▷ X at t
  rw [γ.actionCoefficient_spec hf, γ.actionCoefficient_spec hf] at t
  exact t

theorem actionCoefficient_tensor (A B' : D) :
    ((d) (A ⊗ B')).inv =
      (α_ Z.obj A.obj B'.obj).inv ≫ ((d) A).inv ▷ B'.obj ≫ (α_ A.obj Z.obj B'.obj).hom ≫
      A.obj ◁ ((d) B').inv ≫ (α_ A.obj B'.obj Z.obj).inv := by
  apply (inverse_hexagon_iff ((d) A) ((d) B') ((d) (A ⊗ B'))).mp
  apply γ.cancel_component hf g
  intro X hx
  let m : M g := ⟨X,hx⟩
  apply (move_tensor_iff _ _ _ X).mp
  have t := congrArg InducedCategory.Hom.hom (μₗ_associativity (J).toFunctor A B' m)
  change (μₗ (J).toFunctor (A ⊗ B') m).hom ≫ Z.obj ◁ (α_ A.obj B'.obj X).hom =
    (α_ A.obj B'.obj (Z.obj ⊗ X)).hom ≫ A.obj ◁ (μₗ (J).toFunctor B' m).hom ≫
      (μₗ (J).toFunctor A (B' ⊙ₗ m)).hom at t
  rw [γ.actionCoefficient_spec hf, γ.actionCoefficient_spec hf, γ.actionCoefficient_spec hf] at t
  exact t

end CatLib.FusionGrading
