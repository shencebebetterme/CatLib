/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:57:40 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.BraidedAction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Multiplication on the composite free-module functor

Free extension first by `B` and then by `A` gives a monad on the
base category. Reassociating its tensor factors identifies its unit
and multiplication with those of the braided algebra `A ⊗ B`.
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
attribute [local instance] action
variable (A B)
local notation "T" => leftActionMonad C (A ⊗ B)
local notation "S" => leftActionMonad C B
local notation "R" => leftActionMonad (LeftActionModules C B) A
local notation "j" => Adjunction.comp (Monad.adj S) (Monad.adj R)

theorem composite_unit (X : C) :
    (j).toMonad.η.app X =
      ((λ_ X).inv ≫ η[B] ▷ X) ≫ (λ_ (B ⊗ X)).inv ≫ η[A] ▷ (B ⊗ X) := by
  change (j).unit.app X = _
  rw [Adjunction.comp_unit_app]
  simp only [Monad.adj_unit]
  rfl

theorem composite_counit (M : LeftActionModules (LeftActionModules C B) A) :
    ((j).counit.app M).f.f = A ◁ M.A.a ≫ M.a.f := by
  rw [Adjunction.comp_counit_app]
  simp only [Monad.adj_counit, Monad.Algebra.comp_f, Monad.free_map_f]
  rfl

theorem composite_mult (X : C) :
    (j).toMonad.μ.app X =
      A ◁ ((((α_ B A (B ⊗ X)).inv ≫ (β_ B A).hom ▷ (B ⊗ X)) ≫ (α_ A B (B ⊗ X)).hom) ≫
        A ◁ ((α_ B B X).inv ≫ μ[B] ▷ X)) ≫
      ((α_ A A (B ⊗ X)).inv ≫ μ[A] ▷ (B ⊗ X)) := by
  exact composite_counit A B ((R).free.obj ((S).free.obj X))

def freeIso : ((T) : C ⥤ C) ≅ ((j).toMonad : C ⥤ C) :=
  NatIso.ofComponents (fun X => α_ A B X) (by
    intro X Y f
    exact associator_naturality_right A B f)

theorem freeIso_unit (X : C) :
    (T).η.app X ≫ (α_ A B X).hom = (j).toMonad.η.app X := by
  rw [composite_unit]
  change ((λ_ X).inv ≫ ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ▷ X) ≫ _ = _
  rw [MonoidalCategory.tensorHom_def']
  monoidal

theorem freeIso_mult (X : C) :
    (T).μ.app X ≫ (α_ A B X).hom =
      ((A ⊗ B) ◁ (α_ A B X).hom ≫ (α_ A B (A ⊗ B ⊗ X)).hom) ≫ (j).toMonad.μ.app X := by
  rw [composite_mult]
  change ((α_ (A ⊗ B) (A ⊗ B) X).inv ≫
    (tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])) ▷ X) ≫ _ = _
  rw [tensorμ, MonoidalCategory.tensorHom_def']
  monoidal

/-- The composite monad is the usual braided tensor product algebra monad. -/
def monadIso : (T) ≅ (j).toMonad :=
  MonadIso.mk (freeIso A B) (freeIso_unit A B) (freeIso_mult A B)

end LeftActionModules.Braided

end CatLib
