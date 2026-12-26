/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Internal Homs in a category acted on by a monoidal category, and the algebra of internal
endomorphisms of an object.
-/
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public section
/-! # Internal Homs in module categories -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- An internal Hom from `X` to `Y`, for two objects `X`, `Y` of a category `M` on which the
monoidal category `C` acts: an object `obj` of `C` that represents the functor sending an object
`Z` of `C` to the set of morphisms `Z ⊙ₗ X ⟶ Y`, given with the representing bijections
`homEquiv Z` between the morphisms `Z ⊙ₗ X ⟶ Y` of `M` and the morphisms `Z ⟶ obj` of `C`, which
are natural in `Z`.  In Mathlib's terms the pair `(obj, homEquiv)` is a
`CategoryTheory.Functor.RepresentableBy` of that functor.

Convention: the structure is the data of a representation, its existence is not asserted; C is any monoidal category acting on any category; the bijections are bijections of sets natural in Z, and they are linear of themselves when the action is linear in Z.

See more: egno-tensor-categories p.164 -/
structure InternalHom (X Y : M) where
  obj : C
  homEquiv (Z : C) : (Z ⊙ₗ X ⟶ Y) ≃ (Z ⟶ obj)
  homEquiv_naturality : ∀ {Z Z' : C} (f : Z ⟶ Z') (g : Z' ⊙ₗ X ⟶ Y),
    homEquiv Z (f ⊵ₗ X ≫ g) = f ≫ homEquiv Z' g

variable {C}

end CatLib.TensorCategory
