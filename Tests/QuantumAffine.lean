/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:49:07 +08:00
-/
import CatLib.HopfAlgebra.Quantum.Affine.HighestWeight
import CatLib.HopfAlgebra.Quantum.Affine.ZeroModes

open CatLib.QuantumGroup

variable {I : Type} (D : Datum ℂ I)

example (i : I) : QuantumAffine.zeroModes D (gen D (.E i)) =
    QuantumAffine.x D.toCartanDatum D.q 1 i 0 :=
  QuantumAffine.zeroModes_gen D _

example (i j : I) : D.rootLattice.pairing j (D.rootLattice.root i) = D.pairing i j :=
  D.rootLattice.compatible i j

example [Fintype I] (h : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → D.q ^ n ≠ 1)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine D.toCartanDatum D.q) V]
    [IsScalarTower ℂ (QuantumAffine D.toCartanDatum D.q) V] [FiniteDimensional ℂ V]
    [IsSimpleModule (QuantumAffine D.toCartanDatum D.q) V]
    (h₁ : QuantumAffine.IsTypeOne D.toCartanDatum D.q V) :
    QuantumAffine.IsHighestLWeight D.toCartanDatum D.q V :=
  QuantumAffine.simple_typeOne_isHighestLWeight D.toCartanDatum h D.q hq V h₁
