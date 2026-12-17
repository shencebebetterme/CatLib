/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Presented
public import CatLib.HopfAlgebra.QuantumDouble.UniversalR

/-! # Quantum groups

Vladimir G. Drinfeld (1987). [Source](https://maths-people.anu.edu.au/~nwhite/crystals/drinfeldICM.pdf#page=19)

Construct the quantum double by cross relations, compute its universal R-matrix and compare its modules with the center.

[Paper 76 · scope and proofs](../../docs/papers/Reconstruction.md#p76)
-/

open CategoryTheory CatLib

#check QuantumDouble.multiplicationEquiv
#check QuantumDouble.multiplicationEquiv_tmul
#check QuantumDouble.finrank_presented
#check QuantumDouble.doubleEquiv
#check QuantumDouble.presentedR_eq_sum
#check QuantumDouble.presentedQuasitriangular
#check QuantumDouble.center_fiberEquivalent
