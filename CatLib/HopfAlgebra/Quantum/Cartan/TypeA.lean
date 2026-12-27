/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.Datum
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

@[expose] public section
namespace CatLib.QuantumGroup.CartanDatum

/-- Type A with the minimal positive symmetrizer. -/
def typeA (m : ℕ) : CartanDatum (Fin m) where
  A := CartanMatrix.A m
  diag i := by simp [CartanMatrix.A]
  offDiag_nonpos := CartanMatrix.A_apply_le_zero_of_ne _
  d _ := 1
  pos _ := by decide
  symm i j := by simp [CartanMatrix.A,eq_comm,or_comm]

/-- The Cartan datum for 𝔰𝔩₂. -/
def slTwo : CartanDatum (Fin 1) := typeA 1

end CatLib.QuantumGroup.CartanDatum
