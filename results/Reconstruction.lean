/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 20:01:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Takeuchi
public import CatLib.HopfAlgebra.PointedUniqueness
public import CatLib.TensorCategory.Reconstruction
public import CatLib.TensorCategory.Reconstruction.Quasi.RigidityCriterion
public import CatLib.HopfAlgebra.QuantumDouble.Presented
public import CatLib.HopfAlgebra.QuantumDouble.UniversalR
public import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerField
public import CatLib.HopfAlgebra.LarsonRadfordCriterion
public import CatLib.HopfAlgebra.LarsonRadfordInvolutive

/-! # Reconstructing algebras from categories and fiber functors -/

open CategoryTheory CatLib

/-! ## Coalgebra presentations and Hopf classification -/

-- Present split locally finite categories by comodules and compare pointed presentations.
#check exists_pointedCoalgebra_of_split
#check exists_pointedCoalgebra
#check pointedCoalgebra_unique_of_presentations

-- Recover a finite Hopf algebra from endomorphisms, or a Hopf algebra from a coend.
#check TensorFiberPair.endHopfAlgebra
#check TensorFiberPair.classification
#check LeftDualFiberPair.classification
#check RigidFiberPair.classification

/-! ## Quasi and weak fiber functors -/

-- A quasi-fiber functor reconstructs a quasi-Hopf algebra. Rigidity detects the quasi-antipode.
#check FiberEnd.quasiReconstruction_of_quasiFiber
#check QuasiFiberTensorCategory.end_isQuasiHopf
#check QuasiFiberTensorCategory.classification
#check IntegralTensorCategory.classification
#check QuasiBialgebra.isQuasiHopf_iff_rigid

-- Balanced bimodule data give weak Hopf reconstruction.
#check FiberEnd.Weak.isWeakBialgebra
#check FiberEnd.Weak.isWeakAntipode
#check BimoduleTensor.reconstruction

/-! ## The quantum double and finite-dimensional Hopf algebras -/

-- Identify the double with its presentation and compare representations with the center.
#check QuantumDouble.multiplicationEquiv
#check QuantumDouble.doubleEquiv
#check QuantumDouble.center_fiberEquivalent

-- Nichols–Zoeller freeness gives divisibility of dimensions. Larson–Radford relates semisimplicity and the antipode.
#check free_of_injective_bialgHom
#check finrank_dvd_of_injective_bialgHom_of_field
#check IntegralPairing.cosemisimple_iff_involutive
#check IntegralPairing.cosemisimple_iff_semisimple_representations
