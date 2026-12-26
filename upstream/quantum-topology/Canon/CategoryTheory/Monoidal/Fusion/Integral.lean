/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

@[expose] public section
universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k]

namespace MonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]

namespace MonoidalLeftAction

variable (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

/-- A module category over `C` is **finite semisimple** when its spaces of morphisms have finite
dimension, every object is a direct sum of finitely many simple objects, there are finitely many
simple objects up to isomorphism, and the action is linear in each of its two variables.

See more: egno-tensor-categories p.152
Convention: finite semisimple means semisimple with finitely many classes of simple objects; `C` is meant semisimple, as a fusion category is, so that a bilinear action is exact in the first variable and exactness is not asked separately. -/
structure IsFiniteSemisimple [Linear k C] : Prop where
  finiteDimensional_hom (m n : M) : FiniteDimensional k (m ⟶ n)
  exists_iso_biproduct_simple (m : M) :
    ∃ (n : ℕ) (S : Fin n → M), (∀ i, Simple (S i)) ∧ Nonempty (m ≅ ⨁ S)
  exists_simple_representatives :
    ∃ (n : ℕ) (S : Fin n → M), ∀ m : M, Simple m → ∃ i, Nonempty (m ≅ S i)
  linear_left (X : C) : ∃ _ : (actionLeft M X).Additive, (actionLeft M X).Linear k
  linear_right (m : M) : ∃ _ : (actionRight C m).Additive, (actionRight C m).Linear k

end MonoidalLeftAction

end MonoidalCategory

end CategoryTheory
