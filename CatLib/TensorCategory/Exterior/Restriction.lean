/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:59:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.LeftActionMonad
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Restriction of left modules along an algebra morphism
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MonObj
namespace LeftActionModules
variable {C : Type*} [Category* C] [MonoidalCategory C]

variable {A B : C} [MonObj A] [MonObj B] (u : A ⟶ B) [IsMonHom u]

/-- A morphism of algebras induces a morphism of their action monads. -/
def restrictMap : leftActionMonad C A ⟶ leftActionMonad C B where
  app X := u ▷ X
  naturality X Y f := whisker_exchange u f
  app_η X := by
    change ((λ_ X).inv ≫ η[A] ▷ X) ≫ u ▷ X = (λ_ X).inv ≫ η[B] ▷ X
    rw [assoc, ← comp_whiskerRight, IsMonHom.one_hom]
  app_μ X := by
    change ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ u ▷ X =
      (A ◁ u ▷ X ≫ u ▷ (B ⊗ X)) ≫ (α_ B B X).inv ≫ μ[B] ▷ X
    rw [assoc, ← comp_whiskerRight, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def']
    monoidal

/-- Pull back a left module by precomposing its action. -/
def restrictScalars : LeftActionModules C B ⥤ LeftActionModules C A :=
  Monad.algebraFunctorOfMonadHom (restrictMap u)

theorem restrictScalars_action (M : LeftActionModules C B) :
    ((restrictScalars u).obj M).a = u ▷ M.A ≫ M.a := rfl

theorem restrictScalars_map {M N : LeftActionModules C B} (f : M ⟶ N) :
    ((restrictScalars u).map f).f = f.f := rfl

end LeftActionModules

end CatLib
