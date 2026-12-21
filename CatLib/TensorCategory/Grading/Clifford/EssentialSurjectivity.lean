/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:19:11 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Extension

/-! # Every exact functor on the base extends to an exact graded module functor -/
@[expose] public section
noncomputable section
namespace CatLib.TensorGrading
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G C M : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]
  {γ : TensorGrading G C} {g h : G} {X Y : C} {m n : M}

variable {P Q : Topologizing M}

variable {I : Type*} [MulAction G I] {x y z : I}


attribute [local instance] SubcategoryAction.left SubcategoryAction.right SubcategoryAction.submodule
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped CategoryTheory.Prod
set_option maxHeartbeats 1200000
set_option quotPrecheck false
variable [MonoidalPreadditive C] [∀ m : M, (actionRight C m).Additive]
    (s : γ.Strong) (W : GradedModule γ I M) (x : I)

variable {N : Type*} [Category* N] [Abelian N] [MonoidalLeftAction C N]
    [∀ n : N, (actionRight C n).Additive] (V : GradedModule γ I N)
local notation "A" => (γ.sector x x).obj.FullSubcategory
local notation "P₀" => (W.part x).obj
local notation "Q₀" => (V.part x).obj
local notation "P₁" => (W.part x).obj.FullSubcategory
local notation "Q₁" => (V.part x).obj.FullSubcategory

open MonoidalOpposite
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction ModuleFunctor.toRightLinear
variable (T : W.Slice x V)
local notation "J" => T.obj.toFunctor
local notation "R" => W.pair x
local notation "S" => W.input x V T

namespace GradedModule
variable (k : Type*) [Field k] [Linear k C] [Linear k M] [Linear k N]
    [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft N X).Additive]
    [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, (actionLeft N X).Linear k]
    [∀ m : M, (actionRight C m).Linear k] [∀ n : N, (actionRight C n).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ m : M, PreservesFiniteColimits (actionRight C m)]
    [∀ X : C, PreservesFiniteColimits (actionLeft N X)]
    [∀ n : N, PreservesFiniteColimits (actionRight C n)]
    [MulAction.IsPretransitive G I]

variable [∀ X : C, PreservesFiniteLimits (actionLeft M X)]
    [∀ X : C, PreservesFiniteLimits (actionLeft N X)]

include s k in
theorem essSurj : (W.restriction x V).EssSurj where
  mem_essImage T := by
    let B := W.rexInput x V T k
    let F := (s.induction W x k).lift B
    let e := (s.induction W x k).liftIso B
    have l (X : C) : rightExactLinear k M M (actionLeft M X) :=
      ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
    have r (X : C) : rightExactLinear k N N (actionLeft N X) :=
      ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
    obtain ⟨lin,fac⟩ := (s.inductionSlices W x k).exists_pair_left
      (inputSlices s W x V T k) F.obj F.property e l r
    have : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
    have : PreservesFiniteColimits F.obj := F.property.1
    apply realize s W x V T F.obj e
    intro X Y n
    have a := fac X Y n
    rw [inputSlices_hom] at a
    exact a

end GradedModule
end CatLib.TensorGrading
