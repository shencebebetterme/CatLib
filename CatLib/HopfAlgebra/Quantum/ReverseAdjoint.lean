/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:06:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPower

/-! # The reversed divided adjoints -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
variable {k ι : Type} [Field k] (D : Datum k ι)

/-- Reversal interchanges the left and right powers in the divided adjoint. -/
def reverseAdjoint (s : Half) (i : ι) (z : ℕ) (f : Specialized D) (r : ℕ) : Specialized D :=
  ∑ b ∈ Finset.range (r+1), (-weight (D.param i) ((z : ℤ)-r+1))^b •
    (dp D s i b * f * dp D s i (r-b))

end CatLib.QuantumGroup.Lusztig
