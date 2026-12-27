/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:15:44 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

public import CatLib.TwoCategory.Gray.ExchangeForward
public import CatLib.TwoCategory.Gray.ExchangeLaws
public import CatLib.TwoCategory.Gray.ExchangeTensor

/-! # Left and right actions in a Gray monoid

The cubical tensor pseudofunctor gives two strict actions. The same data
also arise on the endomorphisms of any object of a linear Gray category.
Keep one interchanger, oriented as in the cubical tensor, for both uses.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open CategoryTheory Bicategory
universe w v u

namespace CategoryTheory.Bicategory

/-- The action of a strict 2-functor with specified object map on the hom categories. -/
structure StrictHomAction {B D : Type*} [Bicategory B] [Bicategory D] (f : B → D) where
  /-- The functors on the categories of 1-morphisms. -/
  map (x y : B) : (x ⟶ y) ⥤ (f x ⟶ f y)
  /-- Identity 1-morphisms are preserved. -/
  map_id (x : B) : (map x x).obj (𝟙 x) = 𝟙 (f x)
  /-- Composites of 1-morphisms are preserved. -/
  map_comp {x y z : B} (p : x ⟶ y) (q : y ⟶ z) :
    (map x z).obj (p ≫ q) = (map x y).obj p ≫ (map y z).obj q
  /-- Left whiskering is preserved. -/
  map_whiskerLeft {x y z : B} (p : x ⟶ y) {q q' : y ⟶ z} (θ : q ⟶ q') :
    (map x z).map (p ◁ θ) = eqToHom (map_comp p q) ≫
      ((map x y).obj p ◁ (map y z).map θ) ≫ eqToHom (map_comp p q').symm
  /-- Right whiskering is preserved. -/
  map_whiskerRight {x y z : B} {p p' : x ⟶ y} (η : p ⟶ p') (q : y ⟶ z) :
    (map x z).map (η ▷ q) = eqToHom (map_comp p q) ≫
      ((map x y).map η ▷ (map y z).obj q) ≫ eqToHom (map_comp p' q).symm

/-- On strict bicategories the action on hom categories gives a strict pseudofunctor.
The comparison isomorphisms are the transports along `map_id` and `map_comp`. -/
def StrictHomAction.toStrictPseudofunctor {B D : Type*} [Bicategory B] [Bicategory D]
    [Strict B] [Strict D] {Φ : B → D} (F : StrictHomAction Φ) : StrictPseudofunctor B D :=
  StrictPseudofunctor.mk''
    { obj := Φ
      map := fun {a b} p => (F.map a b).obj p
      map₂ := fun {a b} {_ _} η => (F.map a b).map η
      map₂_id := fun {a b} p => (F.map a b).map_id p
      map₂_comp := fun {a b} {_ _ _} η θ => (F.map a b).map_comp η θ
      map_id := F.map_id
      map_comp := F.map_comp
      map₂_whisker_left := fun {_ _ _} p {_ _} θ => F.map_whiskerLeft p θ
      map₂_whisker_right := fun η q => F.map_whiskerRight η q }

namespace StrictHomAction

variable {B D : Type*} [Bicategory B] [Bicategory D] [Strict B] [Strict D]
    {Φ : B → D} (F : StrictHomAction Φ) {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The action on adjunctions, with both endpoints expressed in the hom functors.
This keeps the transports along identities and composition visible to rewriting. -/
def mapAdjunction (adj : f ⊣ g) : (F.map a b).obj f ⊣ (F.map b a).obj g :=
  F.toStrictPseudofunctor.mapAdjunction adj

@[simp] theorem mapAdjunction_unit (adj : f ⊣ g) :
    (F.mapAdjunction adj).unit =
      eqToHom (F.map_id a).symm ≫ (F.map a a).map adj.unit ≫ eqToHom (F.map_comp f g) :=
  F.toStrictPseudofunctor.mapAdjunction_unit' adj

@[simp] theorem mapAdjunction_counit (adj : f ⊣ g) :
    (F.mapAdjunction adj).counit =
      eqToHom (F.map_comp g f).symm ≫ (F.map b b).map adj.counit ≫ eqToHom (F.map_id b) :=
  F.toStrictPseudofunctor.mapAdjunction_counit' adj

end StrictHomAction

/-- The actions obtained by holding one argument of a tensor product fixed.
No choice of a tensor of two arbitrary 1-morphisms is part of this structure. -/
structure TensorActions (B : Type u) [Bicategory.{w,v} B] [Bicategory.Strict B] where
  tensorObj : B → B → B
  tensorUnit : B
  tensorObj_assoc (a b c : B) : tensorObj (tensorObj a b) c = tensorObj a (tensorObj b c)
  tensorObj_unit_left (a : B) : tensorObj tensorUnit a = a
  tensorObj_unit_right (a : B) : tensorObj a tensorUnit = a
  actLeft (a : B) : StrictHomAction (tensorObj a)
  actRight (b : B) : StrictHomAction (fun x => tensorObj x b)
  tensorLeft_unit (x y : B) : HEq ((actLeft tensorUnit).map x y) (𝟭 (x ⟶ y))
  tensorRight_unit (x y : B) : HEq ((actRight tensorUnit).map x y) (𝟭 (x ⟶ y))
  tensorLeft_tensorLeft (a b x y : B) :
    HEq ((actLeft b).map x y ⋙ (actLeft a).map _ _)
      ((actLeft (tensorObj a b)).map x y)
  tensorRight_tensorRight (a b x y : B) :
    HEq ((actRight a).map x y ⋙ (actRight b).map _ _)
      ((actRight (tensorObj a b)).map x y)
  tensorLeft_tensorRight (a b x y : B) :
    HEq ((actRight b).map x y ⋙ (actLeft a).map _ _)
      ((actLeft a).map x y ⋙ (actRight b).map _ _)
  interchanger {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    ((actRight b).map _ _).obj f ≫ ((actLeft a').map _ _).obj g ≅ ((actLeft a).map _ _).obj g ≫ ((actRight b').map _ _).obj f
  interchanger_naturality_left {a a' b b' : B} {f f' : a ⟶ a'} (η : f ⟶ f') (g : b ⟶ b') :
    (((actRight b).map _ _).map η ▷ ((actLeft a').map _ _).obj g) ≫ (interchanger f' g).hom =
      (interchanger f g).hom ≫ (((actLeft a).map _ _).obj g ◁ ((actRight b').map _ _).map η)
  interchanger_naturality_right {a a' b b' : B} (f : a ⟶ a') {g g' : b ⟶ b'} (θ : g ⟶ g') :
    (((actRight b).map _ _).obj f ◁ ((actLeft a').map _ _).map θ) ≫ (interchanger f g').hom =
      (interchanger f g).hom ≫ (((actLeft a).map _ _).map θ ▷ ((actRight b').map _ _).obj f)
  interchanger_comp_left {a a' a'' b b' : B} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') :
    (interchanger (f ≫ f') g).hom = eqToHom (by rw [StrictHomAction.map_comp]) ≫ (α_ _ _ _).hom ≫
      (((actRight b).map _ _).obj f ◁ (interchanger f' g).hom) ≫ (α_ _ _ _).inv ≫
      ((interchanger f g).hom ▷ ((actRight b').map _ _).obj f') ≫ (α_ _ _ _).hom ≫
      eqToHom (by rw [StrictHomAction.map_comp])
  interchanger_comp_right {a a' b b' b'' : B} (f : a ⟶ a') (g : b ⟶ b') (g' : b' ⟶ b'') :
    (interchanger f (g ≫ g')).hom = eqToHom (by rw [StrictHomAction.map_comp]) ≫ (α_ _ _ _).inv ≫
      ((interchanger f g).hom ▷ ((actLeft a').map _ _).obj g') ≫ (α_ _ _ _).hom ≫
      (((actLeft a).map _ _).obj g ◁ (interchanger f g').hom) ≫ (α_ _ _ _).inv ≫
      eqToHom (by rw [StrictHomAction.map_comp])
  tensorLeft_interchange (c : B) {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    HEq (((actLeft c).map _ _).map (interchanger f g).hom) (interchanger (((actLeft c).map _ _).obj f) g).hom
  tensorRight_interchange (c : B) {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    HEq (((actRight c).map _ _).map (interchanger f g).hom) (interchanger f (((actRight c).map _ _).obj g)).hom
  interchanger_middle (c : B) {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    HEq (interchanger (((actRight c).map _ _).obj f) g).hom (interchanger f (((actLeft c).map _ _).obj g)).hom

namespace TensorActions

variable {B : Type u} [Bicategory.{w,v} B] [Bicategory.Strict B] (M : TensorActions B)

abbrev tensorLeft (A : B) {X Y : B} : (X ⟶ Y) ⥤ (M.tensorObj A X ⟶ M.tensorObj A Y) :=
  (M.actLeft A).map X Y

abbrev tensorRight (A : B) {X Y : B} : (X ⟶ Y) ⥤ (M.tensorObj X A ⟶ M.tensorObj Y A) :=
  (M.actRight A).map X Y

theorem tensorLeft_id (A X : B) : (M.tensorLeft A).obj (𝟙 X) = 𝟙 (M.tensorObj A X) :=
  (M.actLeft A).map_id X

theorem tensorLeft_comp (A : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (M.tensorLeft A).obj (f ≫ g) = (M.tensorLeft A).obj f ≫ (M.tensorLeft A).obj g :=
  (M.actLeft A).map_comp f g

theorem tensorLeft_whiskerLeft (A : B) {X Y Z : B} (f : X ⟶ Y) {g g' : Y ⟶ Z} (β : g ⟶ g') :
    (M.tensorLeft A).map (f ◁ β) = eqToHom (M.tensorLeft_comp A f g) ≫
      ((M.tensorLeft A).obj f ◁ (M.tensorLeft A).map β) ≫ eqToHom (M.tensorLeft_comp A f g').symm :=
  (M.actLeft A).map_whiskerLeft f β

theorem tensorLeft_whiskerRight (A : B) {X Y Z : B} {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) :
    (M.tensorLeft A).map (α ▷ g) = eqToHom (M.tensorLeft_comp A f g) ≫
      ((M.tensorLeft A).map α ▷ (M.tensorLeft A).obj g) ≫ eqToHom (M.tensorLeft_comp A f' g).symm :=
  (M.actLeft A).map_whiskerRight α g

theorem tensorRight_id (A X : B) : (M.tensorRight A).obj (𝟙 X) = 𝟙 (M.tensorObj X A) :=
  (M.actRight A).map_id X

theorem tensorRight_comp (A : B) {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (M.tensorRight A).obj (f ≫ g) = (M.tensorRight A).obj f ≫ (M.tensorRight A).obj g :=
  (M.actRight A).map_comp f g

theorem tensorRight_whiskerLeft (A : B) {X Y Z : B} (f : X ⟶ Y) {g g' : Y ⟶ Z} (β : g ⟶ g') :
    (M.tensorRight A).map (f ◁ β) = eqToHom (M.tensorRight_comp A f g) ≫
      ((M.tensorRight A).obj f ◁ (M.tensorRight A).map β) ≫ eqToHom (M.tensorRight_comp A f g').symm :=
  (M.actRight A).map_whiskerLeft f β

theorem tensorRight_whiskerRight (A : B) {X Y Z : B} {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) :
    (M.tensorRight A).map (α ▷ g) = eqToHom (M.tensorRight_comp A f g) ≫
      ((M.tensorRight A).map α ▷ (M.tensorRight A).obj g) ≫ eqToHom (M.tensorRight_comp A f' g).symm :=
  (M.actRight A).map_whiskerRight α g

/-- The orientation used for pasting diagrams in the four-dimensional state sum. -/
abbrev interchange {A A' X X' : B} (f : A ⟶ A') (g : X ⟶ X') :=
  (M.interchanger f g).symm

end TensorActions
end CategoryTheory.Bicategory

namespace CatLib.TwoCategory.Gray
section
variable {B D : Type*} [Bicategory B] [Bicategory D]
    (F : StrictPseudofunctor B D) {X Y Z : B}

theorem strict_map_whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} (β : g ⟶ g') :
    F.map₂ (f ◁ β) = eqToHom (F.map_comp f g) ≫
      (F.map f ◁ F.map₂ β) ≫ eqToHom (F.map_comp f g').symm := by
  rw [F.map₂_whisker_left, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]
  rfl

theorem strict_map_whiskerRight {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) :
    F.map₂ (α ▷ g) = eqToHom (F.map_comp f g) ≫
      (F.map₂ α ▷ F.map g) ≫ eqToHom (F.map_comp f' g).symm := by
  rw [F.map₂_whisker_right, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]
  rfl

end

namespace MonoidStructure
variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)

/-- The two strict actions and their interchange, extracted from the cubical tensor. -/
def actions : TensorActions B where
  tensorObj := G.obj
  tensorUnit := G.unit
  tensorObj_assoc := G.assoc_obj
  tensorObj_unit_left := G.left_obj
  tensorObj_unit_right := G.right_obj
  actLeft A :=
    { map := G.leftAction A
      map_id := G.map_id_id A
      map_comp := G.L_comp A
      map_whiskerLeft := strict_map_whiskerLeft (G.tensoringLeft A)
      map_whiskerRight := strict_map_whiskerRight (G.tensoringLeft A) }
  actRight A :=
    { map := G.rightAction A
      map_id X := G.map_id_id X A
      map_comp f g := G.R_comp f g A
      map_whiskerLeft := strict_map_whiskerLeft (G.tensoringRight A)
      map_whiskerRight := strict_map_whiskerRight (G.tensoringRight A) }
  tensorLeft_unit := G.leftAction_unit
  tensorRight_unit := G.rightAction_unit
  tensorLeft_tensorLeft := G.leftAction_leftAction
  tensorRight_tensorRight := G.rightAction_rightAction
  tensorLeft_tensorRight := G.leftAction_rightAction
  interchanger := G.interchanger
  interchanger_naturality_left := G.exchange_natural_left
  interchanger_naturality_right := G.exchange_natural_right
  interchanger_comp_left := G.exchange_comp_left
  interchanger_comp_right := G.exchange_comp_right
  tensorLeft_interchange c {_ _ _ _} f g := G.exchange_tensorLeft c f g
  tensorRight_interchange c {_ _ _ _} f g := G.exchange_tensorRight c f g
  interchanger_middle c {_ _ _ _} f g := G.exchange_middle c f g

@[simp] theorem actions_interchange {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    G.actions.interchange f g = (G.interchanger f g).symm := rfl

end MonoidStructure
end CatLib.TwoCategory.Gray
