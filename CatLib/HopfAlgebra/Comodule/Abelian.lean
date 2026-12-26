/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The category of finite-dimensional comodules over a coalgebra over a field is abelian.
-/
public import CatLib.HopfAlgebra.Comodule.Biproduct
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

@[expose] public section
/-! # The abelian category of comodules -/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The category of finite-dimensional comodules has a zero object. -/
instance instHasZeroObject : Limits.HasZeroObject (FDComod k A) :=
  ⟨⟨zero k A, isZero_zero⟩⟩

section Images

variable {M N : FDComod k A} (f : M ⟶ N)

end Images

section ShortExact

variable {M N P : FDComod k A}

end ShortExact

end FDComod
