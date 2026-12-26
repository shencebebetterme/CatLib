/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Module categories over linear monoidal categories: bilinear actions, module categories
over a multitensor category, exact module categories.
-/
public import CatLib.TensorCategory.Existence
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Monoidal.Action.Basic

@[expose] public section
/-! # Module categories over tensor categories -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

/-- A linear module category: the action of a monoidal category `C` with a `k`-linear structure
on a `k`-linear category `M` is `k`-bilinear on morphisms. That is, `f ⊵ₗ m` is additive and
`k`-linear in `f`, and `c ⊴ₗ g` is additive and `k`-linear in `g`; since
`f ⊙ₗₘ g = f ⊵ₗ _ ≫ _ ⊴ₗ g`, this says that the module product bifunctor `C × M ⥤ M` is
`k`-bilinear.

Convention: the action itself, with its associator, unitor and their diagrams, is Mathlib's `MonoidalLeftAction`, an argument of the class; the class adds the `k`-bilinearity of the action functor, for any semiring `k` and any linear monoidal category.

See more: cooke-excision-skein-categories p.7 -/
class ActionLinear (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] : Prop where
  add_actionHomLeft {c c' : C} (f g : c ⟶ c') (m : M) : (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m
  actionHomRight_add (c : C) {m m' : M} (f g : m ⟶ m') : c ⊴ₗ (f + g) = c ⊴ₗ f + c ⊴ₗ g
  smul_actionHomLeft (r : k) {c c' : C} (f : c ⟶ c') (m : M) : (r • f) ⊵ₗ m = r • f ⊵ₗ m
  actionHomRight_smul (r : k) (c : C) {m m' : M} (f : m ⟶ m') : c ⊴ₗ (r • f) = r • c ⊴ₗ f

end CatLib.TensorCategory
