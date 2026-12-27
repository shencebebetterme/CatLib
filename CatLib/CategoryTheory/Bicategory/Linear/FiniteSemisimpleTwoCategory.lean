/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.LocallyFiniteSemisimple
public import CatLib.TwoCategory.Generator
public import CatLib.TwoCategory.Sums
public import CatLib.TwoCategory.SimpleObjectClass
public import CatLib.TwoCategory.Condensation.Splitting
public import CatLib.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
public import CatLib.CategoryTheory.Bicategory.Monad.Bimodule
public import CatLib.TensorCategory.Module.AlgebraObjects
public import CatLib.CategoryTheory.Linear.FiniteSemisimple

@[expose] public section
/-!
# Finite semisimple 2-categories

A linear 2-category over a field is finite semisimple when its categories of 1-morphisms are
finite semisimple, all of its 1-morphisms have adjoints on both sides, it has a zero object and
direct sums of objects, its separable monads split, and it has finitely many simple objects up to
equivalence.

## Main definitions

* `CategoryTheory.Bicategory.SeparableMonadsSplit`: every separable monad splits through an
  adjunction whose counit has a section.
* `CategoryTheory.Bicategory.IsFiniteSemisimpleTwoCategory`: finite semisimple 2-categories.
-/

universe w w' v u

namespace CategoryTheory.Bicategory

variable (B : Type u) [Bicategory.{w', v} B]

variable {B} in
/-- Every separable monad at an object is realized by a separable adjunction. -/
def SeparableMonadsSplitAt (a : B) : Prop :=
  ∀ (p : a ⟶ a) [m : MonObj p], CatLib.IsSeparableAlgebraObject p →
    Nonempty (CatLib.TwoCategory.SeparableSplitting m)

/-- Separable monads split at every object, as in Douglas–Reutter, §1. -/
def SeparableMonadsSplit : Prop := ∀ a : B, SeparableMonadsSplitAt a

variable (k : Type w) [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]

/-- A linear 2-category over a field `k`, one in which both compositions of 2-morphisms are
bilinear, is *finite semisimple* when each category of 1-morphisms
is finite semisimple, every 1-morphism has a left and a right adjoint, there are a zero object
and direct sums of objects, every separable monad splits, and there are only finitely many
equivalence classes of simple objects.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.27
Convention: any field `k` is allowed; an object is simple when its identity 1-morphism is a simple object; splitting of idempotent 2-morphisms is part of semisimplicity of the categories of 1-morphisms. -/
structure IsFiniteSemisimpleTwoCategory : Prop
    extends CatLib.TwoCategory.LocallyFiniteSemisimple k B where
  /-- Every 1-morphism has a left and a right adjoint. -/
  adjoints : CatLib.TwoCategory.HasAdjoints B
  /-- There are a zero object and direct sums of objects. -/
  hasFiniteSums : CatLib.TwoCategory.HasFiniteSums B
  /-- Separable monads split. -/
  separableMonadsSplit : SeparableMonadsSplit B
  /-- There are finitely many simple objects up to equivalence. -/
  finite_equivalenceClasses : Finite (CatLib.TwoCategory.SimpleObjectClass B)

variable {k B} in
/-- The finite biproducts in every hom category are already part of
local finite semisimplicity. -/
theorem IsFiniteSemisimpleTwoCategory.isLocallyAdditive
    (h : IsFiniteSemisimpleTwoCategory B k) : IsLocallyAdditive B where
  toLocallyAdditive := h.toLocallyAdditive
  homBiproducts a b := (h.homSemisimple a b).toHasFiniteBiproducts

end CategoryTheory.Bicategory

namespace CatLib.TwoCategory
open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B]

/-- Unital separable monads split by the original condensation, with
a section of the counit. -/
theorem IsCondensationComplete.separableMonadsSplit (h : IsCondensationComplete B) :
    SeparableMonadsSplit B := by
  intro X p m hp
  exact (h.separable_iff_splits p).mp hp

/-- The decomposed, Cauchy complete form implies the formulation used in
the classification theorem. Only condensations with unit are needed here. -/
theorem FiniteSemisimple.isFiniteSemisimpleTwoCategory
    [∀ X Y : B, Abelian (X ⟶ Y)] (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [h : FiniteSemisimple k B] : IsFiniteSemisimpleTwoCategory B k where
  toLocallyFiniteSemisimple := h.toLocallyFiniteSemisimple
  adjoints := h.toHasAdjoints
  hasFiniteSums := h.complete.1
  separableMonadsSplit := IsCondensationComplete.separableMonadsSplit h.complete.2
  finite_equivalenceClasses := h.finite_equivalenceClasses

end CatLib.TwoCategory
