/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:30:26 +08:00
-/
module

public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Testing a scalar matrix on an independent family -/

@[expose] public section

/-- A matrix is scalar exactly when each row acts with the prescribed scalar
on an independent family. The family need not span the ambient module. -/
theorem LinearIndependent.matrix_eq_smul_one_iff {k V J : Type*}
    [Semiring k] [AddCommMonoid V] [Module k V] [Fintype J] [DecidableEq J]
    {v : J → V} (h : LinearIndependent k v) (A : Matrix J J k) (d : k) :
    A = d • (1 : Matrix J J k) ↔ ∀ i, ∑ j, A i j • v j = d • v i := by
  constructor
  · rintro rfl i
    simp [Matrix.one_apply]
  · intro w
    ext i j
    apply Fintype.linearIndependent_iffₛ.mp h (A i) ((d • (1 : Matrix J J k)) i) ?_ j
    simpa [Matrix.one_apply] using w i
