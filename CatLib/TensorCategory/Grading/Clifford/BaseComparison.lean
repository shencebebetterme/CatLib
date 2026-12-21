/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:17:34 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Input

/-! # Evaluation of a balanced comparison at the unit -/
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
variable (F : M ⥤ N)
    (e : (W.pair x).postcompose F ≅ W.input x V T)
local notation "δ" => e.hom.hom
local notation "u" => (𝟙_ C)

def baseIso (n : P₁) : F.obj n.obj ≅ ((J).obj n).obj :=
  F.mapIso (λₗ[C] n.obj).symm ≪≫ (BalancedBifunctor.forget.mapIso e).app (u,n) ≪≫
    λₗ[C] ((J).obj n).obj

local notation "t" n:max => baseIso W x V T F e n

theorem base_nat {n p : P₁} (f : n ⟶ p) :
    F.map f.hom ≫ (t p).hom = (t n).hom ≫ ((J).map f).hom := by
  have w : F.map (𝟙 (u) ⊙ₗₘ f.hom) ≫ (δ).app (u,p) =
      (δ).app (u,n) ≫ (𝟙 (u) ⊙ₗₘ ((J).map f).hom) := (δ).naturality (𝟙 (u) ×ₘ f)
  erw [id_actionHom,id_actionHom] at w
  change _ ≫ F.map (λₗ[C] p.obj).inv ≫ (δ).app (u,p) ≫ _ =
    (F.map (λₗ[C] n.obj).inv ≫ (δ).app (u,n) ≫ (λₗ[C] ((J).obj n).obj).hom) ≫ _
  rw [← F.map_comp_assoc,← actionUnitIso_inv_naturality,F.map_comp,assoc,
    reassoc_of% w,assoc,assoc]
  erw [← actionUnitIso_hom_naturality]
  rfl

theorem base_unit (n : P₁) : F.map (λₗ[C] n.obj).hom ≫ (t n).hom =
    (δ).app (u,n) ≫ (λₗ[C] ((J).obj n).obj).hom := by
  change _ ≫ F.map (λₗ[C] n.obj).inv ≫ _ = _
  rw [← F.map_comp_assoc,Iso.hom_inv_id,F.map_id,id_comp]
  rfl

theorem compare_first {X Y : C} (f : X ⟶ Y) (n : P₁) :
    F.map (f ⊵ₗ n.obj) ≫ (δ).app (Y,n) =
      (δ).app (X,n) ≫ (f ⊵ₗ ((J).obj n).obj) := by
  have a : F.map (((R).first n).map f) ≫ (δ).app (Y,n) =
      (δ).app (X,n) ≫ ((S).first n).map f := (δ).naturality (f ×ₘ 𝟙 n)
  rw [first_map,input_first] at a
  exact a

theorem base_balance (d : A) (n : P₁) :
    (t (d ⊙ₗ n)).hom = (δ).app (d.obj,n) ≫ (μₗ (J) d n).hom := by
  let f := (λ_ d.obj).hom
  have h : F.map (αₗ (u) d.obj n.obj).hom ≫ (δ).app (u,d ⊙ₗ n) =
      (δ).app ((u) ⊗ d.obj,n) ≫ ((S).balance (u) d n).hom := e.hom.comm _ _ _
  apply (cancel_epi (F.map (f ⊵ₗ n.obj))).mp
  rw [← assoc,compare_first]
  change F.map ((λ_ d.obj).hom ⊵ₗ n.obj) ≫ _ = _
  rw [leftUnitor_actionHom,F.map_comp,assoc]
  erw [base_unit W x V T F e (d ⊙ₗ n),← assoc,h,input_balance,assoc,assoc,← actionUnitIso_hom_naturality]
  simp only [f,leftUnitor_actionHom,assoc]

variable [F.LeftLinear C]
    (fac : ∀ (X Y : C) (n : (W.part x).obj.FullSubcategory),
      μₗ F X (Y ⊙ₗ n.obj) ≫ F.map (αₗ X Y n.obj).inv ≫ e.hom.hom.app (X ⊗ Y,n) =
        X ⊴ₗ e.hom.hom.app (Y,n) ≫ (αₗ X Y (T.obj.toFunctor.obj n).obj).inv)

include fac in
theorem base_action (X : C) (n : P₁) :
    μₗ F X n.obj ≫ (δ).app (X,n) = X ⊴ₗ (t n).hom := by
  let f := (ρ_ X).hom
  have h := congrArg (· ≫ f ⊵ₗ ((J).obj n).obj) (fac X (u) n)
  simp only [assoc] at h
  erw [← compare_first W x V T F e f n] at h
  simp only [f,rightUnitor_actionHom,← F.map_comp_assoc,Iso.inv_hom_id_assoc] at h
  apply (cancel_epi (X ⊴ₗ F.map (λₗ[C] n.obj).hom)).mp
  rw [μₗ_naturality_right_assoc,← actionHomRight_comp,base_unit,actionHomRight_comp]
  exact h

end GradedModule
end CatLib.TensorGrading
