/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-27 13:56:34 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Presentation

/-! # The simply laced quantum datum of type A -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Datum

variable {k : Type*} [Field k] (q : kˣ)

/-- The datum of type A with every symmetrizer equal to one. -/
def typeA (m : ℕ) (ok : (q:k) ≠ (q:k)⁻¹) : Datum k (Fin m) where
  A := CartanMatrix.A m
  diag i := by simp [CartanMatrix.A]
  offDiag_nonpos := CartanMatrix.A_apply_le_zero_of_ne _
  d _ := 1
  pos _ := by decide
  symm i j := by simp [CartanMatrix.A,eq_comm,or_comm]
  q := q
  admissible _ := by simpa using ok

end CatLib.QuantumGroup.Datum
