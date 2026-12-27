/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:06:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LatticeDatum
public import CatLib.HopfAlgebra.Quantum.TorusMonomial

/-! # The root lattice of a quantum group -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

variable {I : Type*}

/-- The lattice in which each simple root is a basis vector. -/
def Datum.rootLattice {k : Type*} [Field k] (D : Datum k I) : LatticeDatum D (I →₀ ℤ) where
  root i := Finsupp.single i 1
  pairing := D.rootPairing
  compatible i j := by simp [CartanDatum.rootPairing]

end CatLib.QuantumGroup
