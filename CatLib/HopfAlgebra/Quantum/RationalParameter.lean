/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:09:03 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.GenericParameter
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # The indeterminate as a quantum parameter -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

/-- The indeterminate in a rational function field has infinite multiplicative order. -/
theorem not_isOfFinOrder_X (K : Type*) [Field K] :
    ¬ IsOfFinOrder (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero) := by
  intro h
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hX : (RatFunc.X : RatFunc K) ^ n = 1 := by
    simpa using congrArg Units.val hpow
  apply (RatFunc.transcendental_X (K := K)).pow hn
  rw [hX]
  exact isAlgebraic_one

/-- The generic parameter over the field of rational functions. -/
def Datum.rationalFunction {I : Type*} (C : CartanDatum I) (K : Type*) [Field K] :
    Datum (RatFunc K) I :=
  Datum.ofInfiniteOrder C (not_isOfFinOrder_X K)

end CatLib.QuantumGroup
