/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:06:07 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndOuterIso
public import CatLib.TensorCategory.Module.CentralProductTensor

/-! # Combining the outer lineators

Applying two outer actions in succession and combining the acting objects
agrees with first combining the actions and applying the two lineators.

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

open Functor.Monoidal Functor.LaxMonoidal

local notation "r" y:max m:max n:max => (T.outer.rightIso m n y).hom
local notation "l" x:max m:max n:max => (T.outer.leftIso x m n).hom
local notation "j" Z:max Y:max h:max m:max => ((αᵣ m Z Y).inv ≫ m ⊴ᵣ h)

theorem outerFrame_right (x : C) (z y u : E) (h : z ⊗ y ⟶ u)
    (m : M.carrier) (n : N.carrier) :
    δₗ (R P.carrier y) x ((b m n) ⊙ᵣ z) ≫ x ⊴ₗ (j z y h (b m n)) ≫
        (outerFrame T x u m n).hom =
      (outerFrame T x z m n).hom ⊵ᵣ y ≫ (r y (x ⊙ₗ m) (n ⊙ᵣ z)) ≫
        ((W).second (x ⊙ₗ m)).map (j z y h n) := by
  have w := T.outer.right_mul m n z y u h
  rw [← assoc] at w
  change _ ≫ _ ≫ x ⊴ₗ (r u m n) ≫ (l x m (n ⊙ᵣ u)) =
    (x ⊴ₗ (r z m n) ≫ (l x m (n ⊙ᵣ z))) ⊵ᵣ y ≫ _ ≫ _
  erw [← actionHomRight_comp_assoc, w, actionHomRight_comp, actionHomRight_comp,
    assoc, assoc, ← δₗ_naturality_right_assoc (R P.carrier y) x (r z m n),
    T.outer.left_naturality, ← T.outer.outer_interchange_assoc, δₗ_comp_μₗ_assoc,
    MonoidalRightAction.comp_actionHomLeft, assoc]
  rfl

theorem outerFrame_tensor (x w : C) (z y u : E) (h : z ⊗ y ⟶ u)
    (m : M.carrier) (n : N.carrier) :
    x ⊴ₗ δₗ (R P.carrier y) w ((b m n) ⊙ᵣ z) ≫ x ⊴ₗ w ⊴ₗ (j z y h (b m n)) ≫
      (αₗ x w ((b m n) ⊙ᵣ u)).inv ≫ (outerFrame T (x ⊗ w) u m n).hom =
    x ⊴ₗ ((outerFrame T w z m n).hom ⊵ᵣ y) ≫
      (outerFrame T x y (w ⊙ₗ m) (n ⊙ᵣ z)).hom ≫
      (B).map ((αₗ x w m).inv ×ₘ (j z y h n)) := by
  let := T.outer.leftLinear (n ⊙ᵣ u)
  change _ ≫ _ ≫ _ ≫ (x ⊗ w) ⊴ₗ (r u m n) ≫ _ =
    _ ≫ (x ⊴ₗ (r y (w ⊙ₗ m) (n ⊙ᵣ z)) ≫ _) ≫ _
  have e := actionAssocIso_inv_naturality (𝟙 x) (𝟙 w) (r u m n)
  simp only [id_actionHom, id_tensorHom_id] at e
  erw [← reassoc_of% e, ← μₗ_associativity_inv ((W).first (n ⊙ᵣ u)) x w m,
    ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, assoc,
    ← actionHomRight_comp_assoc, assoc, assoc, outerFrame_right T w z y u h m n,
    actionHomRight_comp, actionHomRight_comp, assoc, assoc, reassoc_of% T.outer.left_naturality,
    assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  change (B).map (𝟙 _ ×ₘ (j z y h n)) ≫ (B).map ((αₗ x w m).inv ×ₘ 𝟙 _) = _
  rw [← (B).map_comp]
  simp only [prod_comp, id_comp, comp_id]

end CatLib.FiniteBimoduleCategory
