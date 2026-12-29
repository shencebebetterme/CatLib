/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:47:47 +08:00
-/
module

public import CatLib.Models.SlTwo.FundamentalPhase
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The order of the symmetric quantum parameter -/

@[expose] public section
namespace CatLib.SlTwo

theorem qPhase_pow (k n m : ℕ) : qPhase k n ^ m = qPhase k (n*m) := by
  induction m with
  | zero => simp [qPhase]
  | succ m ih => rw [pow_succ, ih, Nat.mul_succ, qPhase_add]

/-- The square of the symmetric parameter is primitive of order `k+2`. -/
theorem isPrimitiveRoot_qPhase_two (k : ℕ) : IsPrimitiveRoot (qPhase k 2) (k+2) := by
  convert Complex.isPrimitiveRoot_exp (k+2) (by omega) using 1
  unfold qPhase
  congr 1
  push_cast
  ring

end CatLib.SlTwo
