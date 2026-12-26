/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The Deligne tensor product of finite tensor categories and of finite bimodule categories,
as relations: the monoidal product of objects and of 1-morphisms of the 3-category of
finite tensor categories.
-/
public import Canon.TensorCat.DeligneTensor
public import Canon.TensorCat.TC.Cells
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
/-! # The monoidal product of finite tensor categories and of finite bimodule categories -/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

/-- A presentation of the finite tensor category `E` as a Deligne tensor product of the
finite tensor categories `C` and `D`: a functor `C × D ⥤ E`, `(c, d) ↦ c ⊠ d`, that is
universal among the functors out of `C × D` that are right exact and linear in each
variable, together with a monoidal structure on it for the componentwise tensor product of
`C × D`, so that `(c ⊠ d) ⊗ (c' ⊠ d') ≅ (c ⊗ c') ⊠ (d ⊗ d')` coherently. Two presentations differ by
a right exact linear monoidal equivalence
(`TensorCat.FinTensorCat.Product.exists_monoidalEquivalence`), and the tensor product of `E` is the
functor `(T_C ⊠ T_D) ∘ (23)` from which EGNO 4.6.1 constructs it
(`TensorCat.FinTensorCat.Product.exists_tensorIso`).

See more: dsps-dualizable-tensor-categories p.42
See more: egno-tensor-categories p.90 -/
structure FinTensorCat.Product (C D E : FinTensorCat.{w, v, u} k) where
  /-- The functor `(c, d) ↦ c ⊠ d`. -/
  functor : C.carrier × D.carrier ⥤ E.carrier
  /-- The functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The functor is a universal right exact bilinear functor. -/
  isDeligneTensorProduct : IsDeligneTensorProduct k (Functor.curry.obj functor)

namespace FinTensorCat.Product

open Functor.LaxMonoidal Functor.OplaxMonoidal

instance instMonoidal {C D E : FinTensorCat.{w, v, u} k} (T : Product C D E) :
    T.functor.Monoidal :=
  T.monoidal

variable {C₁ C₂ C₃ E₁₂ E₂₃ W : FinTensorCat.{w, v, u} k}

end FinTensorCat.Product

section ExternalProduct

open Functor.OplaxMonoidal

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}

end ExternalProduct

end TensorCat
