/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, RingTheory.FrobeniusPerronDim.
-/
module
public import CatLib.RingTheory.FrobeniusPerronDim
public import CatLib.RingTheory.ZPlusRing.Properties

@[expose] public section
/-! # Frobenius–Perron dimensions in a `ℤ₊`-ring -/

open Module
open scoped TensorProduct

variable {ι A : Type*} [Ring A]

namespace ZPlusRingB

/-- The **Frobenius–Perron dimension of a fusion ring** `A` with basis `b`: the sum over the
basis elements `X` of `FPdim X ^ 2`.  It is the Frobenius–Perron dimension of the canonical
regular element `∑ FPdim X • X`.

The sum is a `finsum`; it is `0` when infinitely many terms are non-zero, a case that does not
occur in a fusion ring, whose rank is finite.

Convention: the sum is formed for every ring with a `ℤ`-basis and is `0` when infinitely many terms are non-zero, which does not happen in a fusion ring, whose rank is finite.

See more: egno-tensor-categories p.72
See more: egno-tensor-categories p.72 -/
noncomputable def FPdimRing (b : Basis ι ℤ A) : ℝ :=
  ∑ᶠ i, FPdim b (b i) ^ 2

end ZPlusRingB
