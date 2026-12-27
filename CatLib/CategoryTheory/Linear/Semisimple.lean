/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Schur
public import Mathlib.Algebra.Field.Defs
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Simple
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section
/-! # Semisimple preadditive categories

Use the CatLib decomposition and Schur conditions. A semisimple category
also has all finite biproducts and split idempotents.

See Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for
4-manifolds*, §1.1.
-/

open CategoryTheory.Limits
universe v u

namespace CategoryTheory

/-- A Schur decomposition with all finite biproducts and split idempotents. -/
class IsSemisimpleCategory (C : Type u) [Category.{v} C] [Preadditive C] : Prop extends
    CatLib.HasSchurDecomposition C, HasFiniteBiproducts C, IsIdempotentComplete C

end CategoryTheory
