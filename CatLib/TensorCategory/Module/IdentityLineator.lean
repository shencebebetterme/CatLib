/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:30:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactPair
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # Changing a module action along an equivariant identity -/

@[expose] public section
noncomputable section
namespace CatLib.IdentityLineator
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    (s : MonoidalLeftAction C M) (t : MonoidalLeftAction C M)
    (a : @Functor.LeftLinear M M _ _ (𝟭 M) C _ _ s t)

/-- The same underlying identity, with the actions interchanged. -/
def backward [RightRigidCategory C] : @ModuleFunctor C _ _ M M _ _ t s :=
  @ModuleFunctor.mk C _ _ M M _ _ t s (𝟭 M) (@ModuleAdjunction.rightAdjointLinear C M M _ _ _ _ s t _ _
    (Adjunction.id (C := M)) (@Functor.LeftLinear.toOplaxLeftLinear M M _ _ _ C _ _ s t a) _)

def forward : @ModuleFunctor C _ _ M M _ _ s t := @ModuleFunctor.mk C _ _ M M _ _ s t (𝟭 M) a

def iso (X : C) (m : M) : (@actionLeft C M _ _ _ t X).obj m ≅ (@actionLeft C M _ _ _ s X).obj m :=
  @μₗIso M M _ _ (𝟭 M) C _ _ s t a X m

variable [RightRigidCategory C]

theorem backward_map (X : C) (m : M) :
    @μₗ M M _ _ _ C _ _ t s (@Functor.LeftLinear.toLaxLeftLinear M M _ _ _ C _ _ t s (@ModuleFunctor.linear C _ _ M M _ _ t s (backward s t a))) X m = (iso s t a X m).inv := by
  have w := @ModuleAdjunction.lineator_counit C M M _ _ _ _ s t _ _
    (Adjunction.id (C := M)) (@Functor.LeftLinear.toOplaxLeftLinear M M _ _ _ C _ _ s t a) X m
  change @μₗ M M _ _ _ C _ _ t s (@Functor.LeftLinear.toLaxLeftLinear M M _ _ _ C _ _ t s (@ModuleFunctor.linear C _ _ M M _ _ t s (backward s t a))) X m ≫ 𝟙 _ =
    (iso s t a X m).inv ≫ (letI := t; X ⊴ₗ 𝟙 m) at w
  simp only [actionHomRight_id,Category.comp_id] at w
  erw [Category.comp_id] at w
  exact w

/-- Conjugation between two actions identified by an equivariant identity. -/
def change (F : @ModuleFunctor C _ _ M M _ _ t t) : @ModuleFunctor C _ _ M M _ _ s s :=
  @ModuleFunctor.comp C _ _ M M _ _ s t M _ s
    (@ModuleFunctor.comp C _ _ M M _ _ s t M _ t (forward s t a) F) (backward s t a)

theorem change_map (F : @ModuleFunctor C _ _ M M _ _ t t) (X : C) (m : M) :
    @μₗ M M _ _ _ C _ _ s s (@Functor.LeftLinear.toLaxLeftLinear M M _ _ _ C _ _ s s (@ModuleFunctor.linear C _ _ M M _ _ s s (change s t a F))) X m =
    (iso s t a X (F.toFunctor.obj m)).inv ≫ @μₗ M M _ _ _ C _ _ t t F.linear.toLaxLeftLinear X m ≫
      F.toFunctor.map (iso s t a X m).hom := by
  exact congrArg (fun g => g ≫ μₗ F.toFunctor X m ≫ F.toFunctor.map (iso s t a X m).hom)
    (backward_map s t a X (F.toFunctor.obj m))

end CatLib.IdentityLineator
