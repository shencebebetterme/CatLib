/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section
/-!
# Totally positive elements
-/

namespace Canon

/-- An element of a field of characteristic zero is totally positive if it is algebraic over `ℚ`
and each complex root of its minimal polynomial, that is, each of its Galois conjugates, is a
positive real number.

-/
def IsTotallyPositive {k : Type*} [Field k] [CharZero k] (α : k) : Prop :=
  IsAlgebraic ℚ α ∧
    ∀ w : ℂ, Polynomial.aeval w (minpoly ℚ α) = 0 → w.im = 0 ∧ 0 < w.re

end Canon
