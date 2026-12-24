/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:33:47 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.ActionExact
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Braiding interchanges the two actions on left modules
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open BraidedCategory MonObj
namespace LeftActionModules.Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] {M N : LeftActionModules C B} {X Y Z : C}

attribute [local instance] rightAction

/-- The braided left action of FGS (29) is isomorphic, object by object,
to ordinary tensoring on the right. -/
def swap (M : LeftActionModules C B) (X : C) : M ⊙ᵣ X ≅ X ⊙ₗ M :=
  Monad.Algebra.isoMk (β_ M.A X) (by
    change B ◁ (β_ M.A X).hom ≫ ((translate B X).obj M).a =
      ((α_ B M.A X).inv ≫ M.a ▷ X) ≫ (β_ M.A X).hom
    erw [translate_action, assoc (α_ B M.A X).inv, braiding_naturality_left, braiding_tensor_left_hom]
    simp only [assoc, Iso.inv_hom_id_assoc])

theorem swap_hom (M : LeftActionModules C B) (X : C) :
    (swap M X).hom.f = (β_ M.A X).hom := rfl

theorem swap_natural (M : LeftActionModules C B) (f : X ⟶ Y) :
    (swap M X).hom ≫ f ⊵ₗ M = M ⊴ᵣ f ≫ (swap M Y).hom :=
  Monad.Algebra.Hom.ext (braiding_naturality_right M.A f).symm

end LeftActionModules.Braided

end CatLib
