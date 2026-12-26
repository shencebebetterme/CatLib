/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:01:23 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger
public import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-! # Dagger-compatible left actions -/

@[expose] public section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction

/-- An action by dagger functors with unitary associativity and unit constraints. -/
class DaggerAction (C M : Type*) [Category* C] [Category* M] [MonoidalCategory C]
    [DaggerCategory C] [DaggerCategory M] [MonoidalLeftAction C M] : Prop where
  acting {X Y : C} (f : X ⟶ Y) (m : M) : dagger (f ⊵ₗ m) = dagger f ⊵ₗ m
  acted (X : C) {m n : M} (f : m ⟶ n) : dagger (X ⊴ₗ f) = X ⊴ₗ dagger f
  assoc (X Y : C) (m : M) : IsUnitaryIso (αₗ X Y m)
  unit (m : M) : IsUnitaryIso (λₗ[C] m)

namespace DaggerAction
variable {C M : Type*} [Category* C] [Category* M] [MonoidalCategory C]
  [DaggerCategory C] [DaggerCategory M] [MonoidalLeftAction C M] [DaggerAction C M]

/-- Joint naturality of the adjoint in the two action variables. -/
theorem dagger_actionHom {X Y : C} {m n : M} (f : X ⟶ Y) (g : m ⟶ n) :
    dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g := by
  rw [actionHom_def, DaggerCategory.dagger_comp, acting, acted, actionHom_def']

theorem dagger_assoc (X Y : C) (m : M) : dagger (αₗ X Y m).hom = (αₗ X Y m).inv :=
  assoc X Y m

end DaggerAction

/-- To check compatibility with both whiskerings it suffices to check the bifunctor. -/
theorem DaggerAction.of_actionHom {C M : Type*} [Category* C] [Category* M] [MonoidalCategory C]
    [DaggerCategory C] [DaggerCategory M] [MonoidalLeftAction C M]
    (h : ∀ ⦃X Y : C⦄ ⦃m n : M⦄ (f : X ⟶ Y) (g : m ⟶ n),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g)
    (a : ∀ (X Y : C) (m : M), IsUnitaryIso (αₗ X Y m))
    (u : ∀ m : M, IsUnitaryIso (λₗ[C] m)) : DaggerAction C M where
  acting f m := by rw [← actionHom_id, h, DaggerCategory.dagger_id, actionHom_id]
  acted X {_ _} g := by rw [← id_actionHom, h, DaggerCategory.dagger_id, id_actionHom]
  assoc := a
  unit := u

end CatLib.Unitary.Modules
