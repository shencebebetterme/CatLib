/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:22:34 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.EssentialSurjectivity
public import CatLib.TensorCategory.Grading.Clifford.FullFaithful
public import Mathlib.CategoryTheory.Skeletal

/-! # Classification of graded module functors by restriction -/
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
/-- Galindo, Theorem 3.8(2), including all equivariant natural transformations. -/
theorem functors : (W.restriction x V).IsEquivalence :=
  { faithful := faithful s W x V, full := full s W x V k, essSurj := essSurj s W x V k }

/-- Restricting to the chosen component induces a bijection on isomorphism classes. -/
def classes : Skeleton (W.Graded V) ≃ Skeleton (W.Slice x V) :=
  letI := functors s W x V k
  (W.restriction x V).asEquivalence.skeletonEquiv

theorem classes_apply (H : W.Graded V) :
    classes s W x V k (toSkeleton H) = toSkeleton (W.restrict x V H) := by
  apply toSkeleton_eq_toSkeleton_iff.mpr
  exact ⟨(W.restriction x V).mapIso ((skeletonEquivalence (W.Graded V)).counitIso.app H)⟩

end GradedModule
end CatLib.TensorGrading
