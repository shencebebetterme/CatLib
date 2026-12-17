/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Antipode
public import CatLib.TensorCategory.Reconstruction.Quasi.Comparison
public import CatLib.TensorCategory.Reconstruction.Quasi.HopfClassification

/-! # Tannaka–Krein theorem for quasi-Hopf algebras and other results

Shahn Majid (1992). [Source](https://doi.org/10.1090/conm/134/1187289)

Reconstruct a finite quasi-Hopf algebra from a rigid finite category and its quasi-fiber functor.

[Paper 75 · scope and proofs](../../docs/papers/Reconstruction.md#p75)
-/

open CategoryTheory CatLib

#check FiberEnd.quasiReconstruction_of_quasiFiber
#check FiberEnd.reconstructedQuasiAntipode
#check QuasiFiberTensorCategory.end_isQuasiHopf
#check QuasiFiberTensorCategory.classification
