/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Duality for actions of monoidal categories (§7.1.6) -/

@[expose] public section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]
variable (M : Type*) [Category* M] [MonoidalLeftAction C M]

/-- Acting by an inverse is the inverse of the induced action map. -/
theorem actionIso_inv {S T : C} (e : S ≅ T) (m : M) : e.inv ⊵ₗ m = inv (e.hom ⊵ₗ m) := by
  simp

/-- The action pentagon expressed as the action of the ambient associator. -/
theorem actionAssociator_hom (a b c : C) (m : M) :
    (α_ a b c).hom ⊵ₗ m = (αₗ (a ⊗ b) c m).hom ≫ (αₗ a b (c ⊙ₗ m)).hom ≫
      a ⊴ₗ (αₗ b c m).inv ≫ (αₗ a (b ⊗ c) m).inv := by
  apply (cancel_mono ((αₗ a (b ⊗ c) m).hom ≫ a ⊴ₗ (αₗ b c m).hom)).1
  simp

/-- The coevaluation and evaluation act as the unit and counit of an adjunction
on every left module category. -/
def actionDualAdjunction (X Y : C) [ExactPairing X Y] : actionLeft M Y ⊣ actionLeft M X where
  unit := (actionUnitNatIso C M).inv ≫ (curriedAction C M).map (η_ X Y) ≫
    ((actionAssocNatIso C M).hom.app X).app Y
  counit := ((actionAssocNatIso C M).inv.app Y).app X ≫ (curriedAction C M).map (ε_ X Y) ≫
    (actionUnitNatIso C M).hom
  left_triangle_components m := by
    change Y ⊴ₗ ((λₗ[C] m).inv ≫ (η_ X Y) ⊵ₗ m ≫ (αₗ X Y m).hom) ≫
      (αₗ Y X (Y ⊙ₗ m)).inv ≫ (ε_ X Y) ⊵ₗ (Y ⊙ₗ m) ≫ (λₗ[C] (Y ⊙ₗ m)).hom = 𝟙 (Y ⊙ₗ m)
    have snake : (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by simp
    have h := congrArg (fun f => f ⊵ₗ m) snake
    simp only [comp_actionHomLeft, id_actionHomLeft] at h
    simpa [-actionHomLeft_action, actionAssociator_hom, -inv_actionHomLeft, actionIso_inv, whiskerRight_actionHomLeft, Category.assoc] using h
  right_triangle_components m := by
    change ((λₗ[C] (X ⊙ₗ m)).inv ≫ (η_ X Y) ⊵ₗ (X ⊙ₗ m) ≫ (αₗ X Y (X ⊙ₗ m)).hom) ≫
      X ⊴ₗ ((αₗ Y X m).inv ≫ (ε_ X Y) ⊵ₗ m ≫ (λₗ[C] m).hom) = 𝟙 (X ⊙ₗ m)
    have snake : (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = 𝟙 X := by simp
    have h := congrArg (fun f => f ⊵ₗ m) snake
    simp only [comp_actionHomLeft, id_actionHomLeft] at h
    simpa [-actionHomLeft_action, actionAssociator_hom, -inv_actionHomLeft, actionIso_inv, whiskerRight_actionHomLeft, Category.assoc] using h

/-- Naturality of the adjunction isomorphism in the acting object, with the
contravariance of its dual given by the adjoint mate. Naturality in the two
module objects is part of the adjunction. -/
theorem actionDualAdjunction_naturality {X Y : C} [HasRightDual X] [HasRightDual Y]
    (f : X ⟶ Y) {m n : M} (g : Xᘁ ⊙ₗ m ⟶ n) :
    (actionDualAdjunction M Y (Yᘁ)).homEquiv m n ((fᘁ) ⊵ₗ m ≫ g) =
      (actionDualAdjunction M X (Xᘁ)).homEquiv m n g ≫ f ⊵ₗ n := by
  change ((λₗ[C] m).inv ≫ η_ Y (Yᘁ) ⊵ₗ m ≫ (αₗ Y (Yᘁ) m).hom) ≫ Y ⊴ₗ ((fᘁ) ⊵ₗ m ≫ g) =
    (((λₗ[C] m).inv ≫ η_ X (Xᘁ) ⊵ₗ m ≫ (αₗ X (Xᘁ) m).hom) ≫ X ⊴ₗ g) ≫ f ⊵ₗ n
  have h := congrArg (fun h => h ⊵ₗ m) (coevaluation_comp_rightAdjointMate f)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft] at h
  simp only [Category.assoc, actionHomRight_comp, action_exchange]
  have h' := h =≫ (αₗ Y (Xᘁ) m).hom
  simpa [-actionHomLeft_action, Category.assoc] using (λₗ[C] m).inv ≫= h' =≫ Y ⊴ₗ g
end CatLib
