/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:49:27 +08:00
-/
module

public import CatLib.AlgebraicTopology.Blob.Circle.Hochschild

public import CatLib.TQFT.DijkgraafWitten
public import CatLib.TQFT.ClassifyingSpace

public import CatLib.CategoryTheory.Linear.Boundary.Classification
public import CatLib.TQFT.FiniteGauge
public import CatLib.TensorCategory.Bimodule.TorusInvariant

/-! # Boundary theories, torus invariants and finite gauge theory -/

-- Simple boundary conditions and their fibres
#check CatLib.BoundaryTheory.isSemisimpleRing_end
#check CatLib.BoundaryTheory.generators
#check CatLib.BoundaryTheory.equivalence_vectorBundles

-- Morita invariance of induction multiplicities and the torus partition matrix
#check Bimod.linearEquiv_shift_regular_hom
#check Bimod.inductionMultiplicity_eq
#check CatLib.TensorCategory.IsSpecialSymmetricFrobenius.commute
#check CatLib.TensorCategory.IsSpecialSymmetricFrobenius.vacuum
#check CatLib.TensorCategory.IsSpecialSymmetricFrobenius.isModularInvariant_iff

-- Finite gauge theory via the groupoid of principal bundles
#check CatLib.groupoidCardinality_congr
#check CatLib.FiniteGauge.PrincipalBundle.autEquivCentralizer
#check CatLib.FiniteGauge.PrincipalBundle.isoClassEquivConjClass
#check CatLib.FiniteGauge.partitionFunction_charted

-- Classifying spaces and the Dijkgraaf–Witten state sum
#check CatLib.FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction
#check Topology.classifyingSpace_isUntwistedDijkgraafWitten

-- The circle and Hochschild homology
#check CatLib.BlobComplex.Circle.nonempty_homologyIso
#check CatLib.BlobComplex.Circle.exists_quasiIso_hochschildComplex
#check CatLib.BlobComplex.Circle.exists_homology_zero_iso_skeinModule
