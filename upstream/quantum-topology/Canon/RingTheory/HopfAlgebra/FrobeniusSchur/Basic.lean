/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Laws and uniqueness of the normalised integral of a semisimple bialgebra.
-/
public import Canon.RingTheory.HopfAlgebra.FrobeniusSchur

@[expose] public section
/-! # The normalised integral -/

open Coalgebra

namespace Hopf

variable (k H : Type*) [Field k] [Ring H] [Bialgebra k H] [IsSemisimpleRing H]

/-- The normalised integral is a left integral. -/
theorem isLeftIntegral_normalizedIntegral : IsLeftIntegral k (normalizedIntegral k H) :=
  (exists_normalizedIntegral k H).choose_spec.1

/-- The normalised integral is a right integral. -/
theorem isRightIntegral_normalizedIntegral : IsRightIntegral k (normalizedIntegral k H) :=
  (exists_normalizedIntegral k H).choose_spec.2.1

/-- The counit of the normalised integral is `1`. -/
theorem counit_normalizedIntegral : counit (R := k) (normalizedIntegral k H) = 1 :=
  (exists_normalizedIntegral k H).choose_spec.2.2

variable {k H}

end Hopf
