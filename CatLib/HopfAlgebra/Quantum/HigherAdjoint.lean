/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:49:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPower

/-! # Higher divided adjoints at a simple root -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
variable {k ι : Type*} [Field k] (D : Datum k ι)

/-- Divided adjoint in the inverse-parameter convention, defined without denominators. -/
def higherAdjoint (s : Half) (i : ι) (z : ℕ) (f : Specialized D) (r : ℕ) : Specialized D :=
  ∑ b ∈ Finset.range (r+1), (-weight (D.param i) ((z : ℤ)-r+1))^b •
    (dp D s i (r-b) * f * dp D s i b)

end CatLib.QuantumGroup.Lusztig
