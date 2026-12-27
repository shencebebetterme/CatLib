/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:04:19 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndTensorExact
public import CatLib.TwoCategory.Modules.Relative.BalancedSquare
public import CatLib.TensorCategory.Module.BalancedCentralTranslations
public import CatLib.TensorCategory.RightModuleMop

/-! # Exterior squares for the outer central actions

The two outer lineators of a relative product are equivariant squares.
Their composite compares the pair of outer central actions with
the action on the relative product.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{u,v} k C D} {N : FiniteBimoduleCategory.{u,v} k D E}
    {P : FiniteBimoduleCategory.{u,v} k C E}
    (T : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier P.carrier)

local notation "U" => mopFunctor M.endCat ⋙ M.toRightExact
local notation "V" => mopFunctor N.endCat ⋙ N.toRightExact
local notation "J" => endTensor T
local notation "B" => T.tensor.obj.toFunctor
local notation "S" => T.toRelativeDeligneTensorProduct
local notation "W" => T.tensor.obj
local notation "K" => mopFunctor P.endCat ⋙ P.toRightExact
local notation "b" m:max n:max => (B).obj (m,n)
local notation "R" A:max Y:max => MonoidalRightAction.actionRight A Y
local notation "L" Z:max => (M.centerLeft.obj Z).1
local notation "H" Z:max => (N.centerRight.obj Z).1
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- The action of the first center commutes with the exterior product. -/
def leftCenterSquare (Z : Center C) :
    TensorSquare T T ((U).obj (L Z)) (𝟙 N) ((K).obj (P.centerLeft.obj Z).1) where
  app m n := T.outer.leftIso Z.1 m n
  naturality f g := T.outer.left_map f g Z.1
  left X m n := by
    let := T.outer.leftLinear n
    let a : ModuleFunctor C M.carrier P.carrier := ⟨(W).first n⟩
    have h := (ModuleFunctor.centralTranslationCrossing Z a).hom.comm X m
    rw [← assoc]
    exact h
  right Y m n := by
    change δₗ (R P.carrier Y) Z.1 (b m n) ≫ Z.1 ⊴ₗ (T.outer.rightIso m n Y).hom ≫
        (T.outer.leftIso Z.1 m (n ⊙ᵣ Y)).hom =
      _ ≫ _ ≫ (B).map (𝟙 _)
    rw [(B).map_id, comp_id]
    apply (cancel_epi (μₗ (R P.carrier Y) Z.1 (b m n))).mp
    rw [μₗ_comp_δₗ_assoc]
    exact (T.outer.interchange Z.1 m n Y).symm

/-- The action of the last center commutes with the exterior product. -/
def rightCenterSquare (Z : Center E) :
    TensorSquare T T (𝟙 M) ((V).obj (H Z)) ((K).obj (P.centerRight.obj Z).1) where
  app m n := T.outer.rightIso m n Z.1
  naturality f g := T.outer.right_map f g Z.1
  left X m n := by
    change _ = _ ≫ _ ≫ (B).map (𝟙 _)
    rw [(B).map_id, comp_id]
    exact T.outer.interchange X m n Z.1
  right Y m n := by
    let := T.outer.rightLinear m
    let := TensorCategory.leftLinearMop (A := E) ((W).second m)
    let a : ModuleFunctor Eᴹᵒᵖ N.carrier P.carrier := ⟨(W).second m⟩
    have h := (ModuleFunctor.centralTranslationCrossing ((CenterOpposite.functor E).obj Z)
      a).hom.comm (mop Y) n
    rw [← assoc]
    exact h

variable (X : Center C) (Y : Center E)
local notation "p" => (K).obj (P.centerRight.obj Y).1 ≫ (K).obj (P.centerLeft.obj X).1
local notation "a" => (rightCenterSquare T Y).comp (leftCenterSquare T X)

/-- Applying both outer central translations to the pure pairing. -/
def outerSquare : TensorSquare T T ((U).obj (L X)) ((V).obj (H Y)) (p) where
  app m n := (a).app m n
  naturality f g := (a).naturality f g
  left A m n := by
    have h := (a).left A m n
    change _ = _ ≫ _ ≫ (B).map ((μₗ ((U).obj (L X)).obj.toFunctor A m ≫
      ((U).obj (L X)).obj.toFunctor.map (𝟙 (A ⊙ₗ m))) ×ₘ 𝟙 _) at h
    rw [CategoryTheory.Functor.map_id, comp_id] at h
    exact h
  right Z m n := by
    have h := (a).right Z m n
    change _ = _ ≫ _ ≫ (B).map (𝟙 _ ×ₘ (𝟙 _ ≫ μₗ ((V).obj (H Y)).obj.toFunctor (mop Z) n)) at h
    rw [id_comp] at h
    exact h

theorem outerSquare_balanced : (outerSquare T X Y).Balanced := by
  intro m d n
  change X.1 ⊴ₗ ((W).balance m d n).hom ⊵ᵣ Y.1 ≫
      X.1 ⊴ₗ (T.outer.rightIso m (d ⊙ₗ n) Y.1).hom ≫ (T.outer.leftIso X.1 m _).hom =
    (X.1 ⊴ₗ (T.outer.rightIso (m ⊙ᵣ d) n Y.1).hom ≫ _) ≫ _
  erw [← actionHomRight_comp_assoc, T.outer.right_balance, actionHomRight_comp, assoc,
    T.outer.left_contract, actionHomRight_id, id_comp, assoc]
  rfl

end CatLib.FiniteBimoduleCategory
