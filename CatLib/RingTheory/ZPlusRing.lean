/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section
/-! # `ℤ₊`-rings, based rings and fusion rings -/

open Module

variable {ι A : Type*} [Ring A]

/-- A basis `b` of a ring over `ℤ` is a **`ℤ₊`-basis** when each product of two basis
elements is a combination of basis elements with non-negative coefficients: in
`b i * b j = ∑ k, c i j k • b k` every structure constant `c i j k = b.repr (b i * b j) k`
is `≥ 0`.

See more: egno-tensor-categories p.66 -/
def IsZPlusBasis (b : Basis ι ℤ A) : Prop :=
  ∀ i j k, 0 ≤ b.repr (b i * b j) k
