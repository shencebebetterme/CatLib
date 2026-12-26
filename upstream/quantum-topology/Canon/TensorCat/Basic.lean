/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Tensor categories over a field: finiteness conditions on linear abelian categories,
semisimplicity, multitensor, tensor, multifusion and fusion categories.
-/
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section
/-! # Tensor and fusion categories -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- An object has finite length when it can be built from a zero object in finitely many
steps, each step passing from a subobject `X` of `Y` to `Y` with simple quotient: there
are a monomorphism `i : X ⟶ Y` and a cokernel `p : Y ⟶ Z` of `i` with `Z` simple. Reading
the steps backwards gives a chain `0 = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of subobjects with simple
successive quotients, that is a Jordan–Hölder series.

See more: egno-tensor-categories p.22 -/
inductive HasFiniteLength : C → Prop
  | zero (X : C) (h : IsZero X) : HasFiniteLength X
  | step {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0) (hi : Mono i)
      (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) (hX : HasFiniteLength X)
      (hZ : Simple Z) : HasFiniteLength Y

end ZeroMorphisms

section Linear

/-- A `k`-linear category is locally finite when it is abelian, its morphism spaces are
finite dimensional over `k`, and each of its objects has finite length. Abelian means
that the given preadditive structure is that of an abelian category.

See more: egno-tensor-categories p.26 -/
class IsLocallyFinite (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] : Prop where
  abelian : ∃ a : Abelian C, a.toPreadditive = ‹Preadditive C›
  finite_hom (X Y : C) : Module.Finite k (X ⟶ Y)
  hasFiniteLength (X : C) : HasFiniteLength X

/-- A `k`-linear abelian category is finite when it is locally finite, has enough
projectives, and has only finitely many simple objects up to isomorphism: some finite
list of simple objects contains an isomorphic copy of every simple object.

See more: egno-tensor-categories p.26 -/
class IsFiniteAbelian (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] : Prop extends IsLocallyFinite k C where
  enoughProjectives : EnoughProjectives C
  finite_simples : ∃ (n : ℕ) (S : Fin n → C),
    (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)

end Linear

section Tensor

end Tensor

end TensorCat
