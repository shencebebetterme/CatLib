module

public import CatLib.HopfAlgebra.Takeuchi
public import CatLib.HopfAlgebra.PointedUniqueness
public import CatLib.HopfAlgebra.ComoduleTensor.Deligne
public import CatLib.TensorCategory.Center.FiniteProducts
public import CatLib.CategoryTheory.Monoidal.FrobeniusTransformations
public import CatLib.TensorCategory.Reconstruction.Weak.Reconstruction
public import CatLib.TensorCategory.Reconstruction.Quasi.HopfClassification
public import CatLib.HopfAlgebra.QuantumDouble.UniversalR
public import CatLib.HopfAlgebra.QuasiRep.Gauge
public import CatLib.TensorCategory.Reconstruction.Quasi.RigidityCriterion
public import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerField
public import CatLib.HopfAlgebra.LarsonRadfordCriterion

/-! # Papers 71–80. Reconstruction and Hopf algebras

Start with a linear realization, then ask which additional structure the
tensor product, the associator and duality induce on its endomorphisms.
See `Reconstruction.md` for source references and hypotheses.
-/

open CategoryTheory CatLib

/-! ## 71. Takeuchi. Pointed coalgebra presentations -/

#check exists_pointedCoalgebra_of_split
#check exists_pointedCoalgebra
#check pointedCoalgebra_unique_of_presentations

/-! ## 72. López Franco. Products of linear categories -/

#check FiniteRightComodule.deligne
#check exists_deligneTensorProduct_of_split
#check exists_deligneTensorProduct
#check exists_finiteAbelianDeligne

/-! ## 73. Day and Pastro. Preservation of duality and invertibility -/

#check mapFrobeniusPairing
#check mapFrobeniusPairing_of_separable
#check isIso_of_pairing_maps
#check isIso_app_of_pairing
#check isIso_of_monoidal_comonoidal

/-! ## 74. McCurdy. Weak reconstruction with a vector space target -/

#check BimoduleTensor.isSeparableFrobenius
#check FiberEnd.Weak.isWeakBialgebra
#check FiberEnd.Weak.isWeakAntipode
#check BimoduleTensor.weakHopf_of_system
#check BimoduleTensor.reconstruction

/-! ## 75. Majid. Finite quasi-monoidal reconstruction -/

#check FiberEnd.quasiReconstruction_of_quasiFiber
#check FiberEnd.reconstructedQuasiAntipode
#check QuasiFiberTensorCategory.end_isQuasiHopf
#check QuasiFiberTensorCategory.classification

/-! ## 76. Drinfeld. Ordered products and the universal R-matrix -/

#check QuantumDouble.multiplicationEquiv
#check QuantumDouble.multiplicationEquiv_tmul
#check QuantumDouble.finrank_presented
#check QuantumDouble.doubleEquiv
#check QuantumDouble.presentedR_eq_sum
#check QuantumDouble.presentedQuasitriangular
#check QuantumDouble.center_fiberEquivalent

/-! ## 77. Drinfeld. Quasi-Hopf representations and gauge equivalence -/

#check QuasiBialgebra.monoidalCategory
#check QuasiBialgebra.GaugeEquiv.quasiFiberEquivalent
#check QuasiAntipode.exactPairing
#check QuasiAntipode.rigidCategory
#check QuasiAntipode.isTensorCategory

/-! ## 78. Schauenburg. Detecting quasi-antipodes by rigidity -/

#check QuasiAntipode.pullback
#check QuasiBialgebra.quasiAntipodeOfRightRigid
#check QuasiBialgebra.isQuasiHopf_iff_rightRigid
#check QuasiBialgebra.isQuasiHopf_iff_rigid
#check QuasiAntipode.bijective

/-! ## 79. Nichols and Zoeller. Freeness and divisibility -/

#check QuasiBialgebra.Embedding.exists_free_basis
#check free_of_injective_bialgHom
#check finrank_dvd_of_injective_bialgHom_of_field

/-! ## 80. Larson and Radford. Cosemisimplicity in characteristic zero -/

#check IntegralPairing.larson_radford
#check IntegralPairing.antipode_sq_eq_one
#check IntegralPairing.antipode_sq_of_cosemisimple
#check IntegralPairing.semisimple_pair_of_involutive
#check IntegralPairing.cosemisimple_iff_involutive
#check IntegralPairing.cosemisimple_iff_semisimple_representations
