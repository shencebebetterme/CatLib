/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:02:13 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.EndofunctorAction
public import CatLib.CategoryTheory.Abelian.DelignePairLift
public import CatLib.CategoryTheory.Abelian.DeligneFunctor

/-! # Right translations on a Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C M : Type*} {N : Type (max (v+1) l)}
    [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
local notation "J" => T.tensor.obj
local notation "U" => 𝟙_ C

def pair : C ⥤ C × M ⥤ C × M where
  obj X := (tensorRight X).prod (𝟭 M)
  map {X Y} f := {
    app p := (p.1 ◁ f) ×ₘ 𝟙 p.2
    naturality := by
      intro p q g
      ext
      · exact (whisker_exchange g.1 f).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

abbrev pure := pair (k := k) (C := C) (M := M) ⋙ (Functor.whiskeringRight (C × M) (C × M) N).obj (J)

theorem bil (X : C) : rightExactBilinear k C M N ((pure T).obj X) :=
  (RightExactBilinearFunctor.precompose T.tensor (⟨tensorRight X,inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩ : RightExactLinearFunctor k C C)
    (⟨𝟭 M,inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩ : RightExactLinearFunctor k M M)).property

def act := T.liftParam (pure T) (bil T)
local notation "R" => act T

theorem rex (X : C) : rightExactLinear k N N ((R).obj X) :=
  T.liftParam_rex (pure T) (bil T) X

def pureIso (X : C) : (J) ⋙ (R).obj X ≅ (pure T).obj X :=
  (T.liftParamIso (pure T) (bil T)).app X

def comp (a X : C) (m : M) :
    ((R).obj X).obj ((J).obj (a,m)) ≅ (J).obj (a ⊗ X,m) := (pureIso T X).app (a,m)

@[reassoc] theorem comp_map {a b X : C} {m n : M} (f : a ⟶ b) (g : m ⟶ n) :
    ((R).obj X).map ((J).map (f ×ₘ g)) ≫ (comp T b X n).hom =
      (comp T a X m).hom ≫ (J).map ((f ▷ X) ×ₘ g) :=
  (pureIso T X).hom.naturality (f ×ₘ g)

@[reassoc] theorem comp_param (a : C) {X Y : C} (f : X ⟶ Y) (m : M) :
    ((R).map f).app ((J).obj (a,m)) ≫ (comp T a Y m).hom =
      (comp T a X m).hom ≫ (J).map ((a ◁ f) ×ₘ 𝟙 m) :=
  NatTrans.congr_app ((T.liftParamIso (pure T) (bil T)).hom.naturality f) (a,m)

end CatLib.RelativeSequence.ExteriorRight
