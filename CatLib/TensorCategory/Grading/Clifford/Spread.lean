/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:21:09 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Restriction
public import CatLib.TensorCategory.Module.FreeTransformation

/-! # Equivariant transformations on the base spread to balanced transformations -/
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
open FreeModulePresentation Functor.OplaxLeftLinear
variable {H K : W.Graded V}
    (u : (W.restriction x V).obj H ⟶ (W.restriction x V).obj K)
local notation "R" => W.pair x
local notation "F" => H.obj.toFunctor
local notation "J" => K.obj.toFunctor

def baseMap : (P₀).ι ⋙ (F) ⟶ (P₀).ι ⋙ (J) :=
  Functor.whiskerRight u.hom.hom (Q₀).ι

local notation "η" => baseMap W x V u
local notation "σ" => FreeModulePresentation.spread (C := C) (η)

theorem base_comm (d : A) (n : P₁) :
    μₗ (F) d.obj n.obj ≫ (η).app (d ⊙ₗ n) =
      d.obj ⊴ₗ (η).app n ≫ μₗ (J) d.obj n.obj :=
  congrArg (fun f => f.hom) (u.hom.comm d n)

theorem spread_eq (X : C) (n : P₁) :
    μₗ (F) X n.obj ≫ (σ).app (X,n) = X ⊴ₗ (η).app n ≫ μₗ (J) X n.obj := by
  change _ ≫ δₗ (F) X n.obj ≫ _ = _
  rw [μₗ_comp_δₗ_assoc]
  rfl

def spreadBalanced : (R).postcompose (F) ⟶ (R).postcompose (J) where
  hom := σ
  comm X d n := by
    change (F).map (αₗ X d.obj n.obj).hom ≫ (σ).app (X,d ⊙ₗ n) =
      (σ).app (X ⊗ d.obj,n) ≫ (J).map (αₗ X d.obj n.obj).hom
    apply (cancel_epi (μₗ (F) (X ⊗ d.obj) n.obj)).mp
    rw [← assoc,μₗ_associativity,assoc,assoc,← assoc (μₗ (F) _ _),spread_eq,assoc,
      μₗ_associativity]
    erw [spread_eq W x V u X (d ⊙ₗ n)]
    rw [← actionHomRight_comp_assoc,base_comm,actionHomRight_comp,
      tensor_actionHomRight,assoc,assoc]
    erw [assoc,Iso.inv_hom_id_assoc]
    rfl

end GradedModule
end CatLib.TensorGrading
