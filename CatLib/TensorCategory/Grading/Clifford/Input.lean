/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:16:33 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Restriction

/-! # Extending a functor on the base component to a balanced pairing -/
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

def input : BalancedBifunctor (A) C (P₁) N :=
  (V.pair x).precompose (ModuleFunctor.id (A)ᴹᵒᵖ C).toFunctor (J)

theorem input_balance (X : C) (d : A) (n : P₁) :
    ((S).balance X d n).hom =
      (αₗ X d.obj ((J).obj n).obj).hom ≫ X ⊴ₗ (μₗ (J) d n).hom := by
  change ((V.pair x).first ((J).obj n)).map (𝟙 _) ≫ _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id,id_comp]
  change _ ≫ (𝟙 X ⊙ₗₘ (μₗ (J) d n).hom) = _
  rw [id_actionHom]
  rfl

theorem input_first (n : P₁) (f : X ⟶ Y) :
    ((S).first n).map f = f ⊵ₗ ((J).obj n).obj := by
  change (f ⊙ₗₘ ((J).map (𝟙 n)).hom) = _
  rw [CategoryTheory.Functor.map_id]
  exact actionHom_id _ _

variable (k : Type*) [Field k] [Linear k C] [Linear k M] [Linear k N]
    [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft N X).Additive]
    [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, (actionLeft N X).Linear k]
    [∀ m : M, (actionRight C m).Linear k] [∀ n : N, (actionRight C n).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ m : M, PreservesFiniteColimits (actionRight C m)]
    [∀ X : C, PreservesFiniteColimits (actionLeft N X)]
    [∀ n : N, PreservesFiniteColimits (actionRight C n)]
    [MulAction.IsPretransitive G I]

def rexInput : RightExactBalancedFunctor (A) C (P₁) N k :=
  (BalancedBifunctor.restrictInputs k (ModuleFunctor.id (A)ᴹᵒᵖ C) T.obj
    (show rightExactLinear k C C (𝟭 C) from ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 C)),inferInstance⟩)
    ⟨T.property.2,ModuleFunctor.linearOfAction k T.obj⟩).obj ⟨_,V.rex x k⟩

def inputSlices : (S).LeftSlices C :=
  (s.inductionSlices V x k).pullFunctor T.obj

omit [Linear k M] [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear k]
    [∀ m : M, (actionRight C m).Linear k] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ m : M, PreservesFiniteColimits (actionRight C m)] in
theorem inputSlices_hom (X Y : C) (n : P₁) :
    ((inputSlices s W x V T k).leftIso X Y n).hom =
      (αₗ X Y ((J).obj n).obj).inv := by
  exact ((s.inductionSlices V x k).slice T.obj n).choose_spec X Y

end GradedModule
end CatLib.TensorGrading
