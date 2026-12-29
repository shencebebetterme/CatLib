/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:16:06 +08:00
-/
module

public import CatLib.TensorCategory.Center.MixedEvaluation

/-! # Outer module constraints for the evaluation pairing -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaModule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

universe u v w
variable {k : Type*} [Field k] {C D E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k E]
    (M : MoritaModule k C D) (P : MoritaModule k C E)
local notation "R" => RightExactModuleFunctor C M.carrier P.carrier k
local notation "A" => (DualModuleCategory C M.carrier k)ᴹᵒᵖ
local notation "J" => M.dual.reverseEquivalence.functor
attribute [local instance] RightExactModuleFunctor.abelian
attribute [local instance] preAction preLinear postAction mixedAction actionLeft_preservesFiniteColimits
local notation "H" => RightExactModuleFunctor C M.carrier P.carrier k
open Functor.LaxLeftLinear Functor.LaxRightLinear

open Functor.OplaxMonoidal
local notation "T" => M.evaluated P

@[instance_reducible] def evalLeft (n : H) : ((T).first n).LeftLinear C := by
  let F := n.obj.toFunctor
  letI : ((T).first n).LaxLeftLinear C := {
    μₗ := μₗ F
    μₗ_naturality_left := by intro X Y f m; rw [M.eval_first P]; exact μₗ_naturality_left F f m
    μₗ_naturality_right := by intro X a b f; rw [M.eval_first P,M.eval_first P]; exact μₗ_naturality_right F X f
    μₗ_associativity := by intro X Y m; rw [M.eval_first P]; exact μₗ_associativity F X Y m
    μₗ_unitality := by intro m; rw [M.eval_first P]; exact μₗ_unitality F m }
  letI (X : C) (m : M.carrier) : IsIso (μₗ ((T).first n) X m) := inferInstanceAs (IsIso (μₗ F X m))
  exact ModuleInternalHom.leftLinearOfIsIso _

theorem post_assoc (m : M.carrier) (n : H) (x y : E) :
    ((T).second m).map (αᵣ n x y).hom = (αᵣ (n.obj.toFunctor.obj m) x y).hom := by
  rw [M.eval_second P]
  let p := n.obj.toFunctor.obj m
  let t := (δ P.dual.translations x y).hom.hom.app p
  change (((((((P.dual.translations.map (𝟙 (x ⊗ y))).hom.hom.app p ≫ t) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) =
    ((t ≫ 𝟙 _) ≫ 𝟙 _)
  rw [CategoryTheory.Functor.map_id]
  simp only [Category.comp_id]
  exact Category.id_comp _

theorem post_unit (m : M.carrier) (n : H) :
    ((T).second m).map (ρᵣ[E] n).hom = (ρᵣ[E] (n.obj.toFunctor.obj m)).hom := by
  rw [M.eval_second P]
  let p := n.obj.toFunctor.obj m
  let t := (η P.dual.translations).hom.hom.app p
  change (((((((P.dual.translations.map (𝟙 (𝟙_ E))).hom.hom.app p ≫ t) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) =
    ((t ≫ 𝟙 _) ≫ 𝟙 _)
  rw [CategoryTheory.Functor.map_id]
  simp only [Category.comp_id]
  exact Category.id_comp _

@[instance_reducible] def evalRight (m : M.carrier) : ((T).second m).RightLinear E where
  μᵣ _ _ := 𝟙 _
  δᵣ _ _ := 𝟙 _
  μᵣ_naturality_right := by intros; rw [M.eval_second P,Category.id_comp,Category.comp_id]; rfl
  μᵣ_naturality_left := by intros; rw [M.eval_second P,M.eval_second P,Category.id_comp,Category.comp_id]; rfl
  δᵣ_naturality_right := by intros; rw [M.eval_second P,Category.id_comp,Category.comp_id]; rfl
  δᵣ_naturality_left := by intros; rw [M.eval_second P,M.eval_second P,Category.id_comp,Category.comp_id]; rfl
  μᵣ_associativity := by
    intros
    erw [M.post_assoc P,MonoidalRightAction.id_actionHomLeft,Category.id_comp,Category.id_comp,Category.comp_id]; rfl
  δᵣ_associativity := by
    intros
    erw [M.post_assoc P,MonoidalRightAction.id_actionHomLeft,Category.id_comp,Category.id_comp,Category.comp_id]; rfl
  μᵣ_unitality := by intros; erw [M.post_unit P,Category.id_comp]; rfl
  δᵣ_unitality_inv n := by
    rw [Category.comp_id]
    apply (cancel_epi ((T).second m |>.map (ρᵣ[E] n).hom)).mp
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,CategoryTheory.Functor.map_id,M.post_unit P]
    exact Iso.hom_inv_id _
  μᵣ_comp_δᵣ _ _ := Category.id_comp _
  δᵣ_comp_μᵣ _ _ := Category.id_comp _

/-- Evaluation intertwines both outer actions and the middle balancing. -/
def evalOuter : (T).OuterActions C E where
  leftLinear := M.evalLeft P
  rightLinear := M.evalRight P
  left_naturality X m {n n'} g := by
    rw [M.eval_second P,M.eval_second P]
    exact (g.hom.comm X m).symm
  right_naturality f n Y := by
    rw [M.eval_first P,M.eval_first P]
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id,Category.id_comp]; rfl
  interchange X m n Y := by
    change _ ≫ _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ _
    erw [Category.comp_id,MonoidalLeftAction.actionHomRight_id,Category.id_comp]; rfl
  balance_left X m d n := by
    rw [M.eval_first P]
    change _ ≫ _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ _
    erw [Category.comp_id,MonoidalLeftAction.actionHomRight_id,Category.id_comp]; rfl
  balance_right m d n Y := by
    rw [M.eval_second P]
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ⊵ᵣ Y ≫ 𝟙 _
    erw [MonoidalRightAction.id_actionHomLeft,Category.id_comp]

end CatLib.MoritaModule
