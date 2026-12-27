/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.Roots
public import Mathlib.Data.Matrix.Mul

@[expose] public section
namespace CatLib.QuantumGroup.CartanDatum
open scoped Matrix

/-- Dominance order on weights. The difference is a nonnegative sum of simple roots. -/
def DominanceLE {I : Type*} [Fintype I] (C : CartanDatum I) (μ ν : I → ℤ) : Prop :=
  ∃ n : I → ℕ, ν - μ = C.A *ᵥ fun i ↦ (n i : ℤ)

end CatLib.QuantumGroup.CartanDatum
