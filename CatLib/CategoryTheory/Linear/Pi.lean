/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:25:28 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Pi
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Products of linear categories

For a dependent family of categories, both the additive and scalar
structures on the morphisms of the product are pointwise.
-/

@[expose] public section
namespace CategoryTheory.PiAbelian
open CategoryTheory.Pi

variable {I : Type*} {M N : I → Type*} [∀ i, Category (M i)] [∀ i, Category (N i)]
    [∀ i, Preadditive (M i)] [∀ i, Preadditive (N i)]

scoped instance eval_additive (i : I) : (eval M i).Additive where
  map_add := by intros; rfl

scoped instance pi_additive (F : ∀ i, M i ⥤ N i) [∀ i, (F i).Additive] :
    (Functor.pi F).Additive where
  map_add := fun {_ _ f g} => funext fun i => (F i).map_add (f := f i) (g := g i)

variable (k : Type*) [Semiring k] [∀ i, Linear k (M i)] [∀ i, Linear k (N i)]

scoped instance eval_linear (i : I) : (eval M i).Linear k where
  map_smul := by intros; rfl

scoped instance pi_linear (F : ∀ i, M i ⥤ N i) [∀ i, (F i).Linear k] :
    (Functor.pi F).Linear k where
  map_smul f r := funext fun i => (F i).map_smul r (f i)

variable {A : Type*} [Category* A] [Preadditive A]

scoped instance pi'_additive (F : ∀ i, A ⥤ M i) [∀ i, (F i).Additive] :
    (Functor.pi' F).Additive where
  map_add := fun {_ _ f g} => funext fun i => (F i).map_add (f := f) (g := g)

scoped instance pi'_linear [Linear k A] (F : ∀ i, A ⥤ M i) [∀ i, (F i).Linear k] :
    (Functor.pi' F).Linear k where
  map_smul f r := funext fun i => (F i).map_smul r f

end CategoryTheory.PiAbelian
