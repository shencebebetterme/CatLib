/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:51:35 +08:00
-/
module

public import CatLib.AlgebraicTopology.Blob.Circle.Hochschild

public import CatLib.TQFT.DijkgraafWitten
public import CatLib.TQFT.ClassifyingSpace
public import CatLib.RepresentationTheory.Projective.CyclicExpansion

public import CatLib.TQFT.FiniteGauge
public import CatLib.CategoryTheory.Linear.Boundary.Classification

public import CatLib.Models.SlTwo.Habiro
public import CatLib.NumberTheory.Habiro.Interpolation
public import CatLib.NumberTheory.Habiro.Formal
public import CatLib.NumberTheory.Habiro.Specialization

-- Foundations and arithmetic
public import CatLib.AlgebraicTopology.ClassifyingSpace
public import CatLib.Analysis.SphericalLaplacian
public import CatLib.CategoryTheory
public import CatLib.CommutativeAlgebra.DivisorReduction
public import CatLib.CommutativeAlgebra.FreeThickenings
public import CatLib.GroupTheory
public import CatLib.LinearAlgebra
public import CatLib.NumberTheory

-- Hopf algebras, representations and Lie theory
public import CatLib.BraidGroup
public import CatLib.TemperleyLieb
public import CatLib.HopfAlgebra
public import CatLib.LieTheory
public import CatLib.Topology.LensSpace.Weighted
public import CatLib.RingTheory.Frobenius.Dualizable
public import CatLib.RingTheory.Frobenius.RankTwo
public import CatLib.Topology.Pachner.BistellarChain
public import CatLib.Topology.Pachner.BistellarInvariance
public import CatLib.RepresentationTheory

-- Tensor categories, modules and reconstruction
public import CatLib.TensorCategory
public import CatLib.TensorCategory.FiniteStructure
public import CatLib.TensorCategory.Module.Duality
public import CatLib.TensorCategory.Module.Morita
public import CatLib.TensorCategory.Module.Frobenius
public import CatLib.TensorCategory.Module.Cohomology
public import CatLib.TensorCategory.Center
public import CatLib.TensorCategory.Crossed
public import CatLib.TensorCategory.Reconstruction
public import CatLib.TensorCategory.Tannaka

-- Fusion rules, centers and categorical symmetry
public import CatLib.FusionRing
public import CatLib.FusionCategory
public import CatLib.FusionCategory.Braided
public import CatLib.FusionCategory.Center
public import CatLib.FusionCategory.Dimension
public import CatLib.FusionCategory.Dimension.DominantGlobalIndex
public import CatLib.FusionCategory.Finiteness
public import CatLib.FusionCategory.Frobenius
public import CatLib.FusionCategory.Grading
public import CatLib.FusionCategory.Symmetric
public import CatLib.FusionCategory.Witt
public import CatLib.Symmetry

-- Modularity and topology
public import CatLib.Modular
public import CatLib.ModularFunctor
public import CatLib.ConformalBlocks

-- Concrete models and higher categories
public import CatLib.Models
public import CatLib.Models.FiniteGroups
public import CatLib.OperatorAlgebra
public import CatLib.TwoCategory

-- Rigidity, classification and applications of low-rank results
public import CatLib.Rigidity
public import CatLib.Classification
public import CatLib.FusionCategory.Grading.DimensionFourIsing
public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification
public import CatLib.FusionCategory.Grading.PrimeSquareTransfer
public import CatLib.Models.VerlindeTwo

/-! # CatLib

Mathematics of tensor categories, fusion rings, low-rank models, Lie theory,
and modular functors. The subject imports above can also be used independently.
Import an individual construction to keep its dependency set small.

* For numbered structure constants, start with `CatLib.FusionRing.Table.Laws`.
  For a categorical realization, use `CatLib.FusionCategory.Grothendieck.TableRealization`.
* `CatLib.Models.RankTwo.Realizations` and `CatLib.Models.RankThree.UnitaryRealizations`
  construct the small models independently of the classification theorems.
* The book chapters and paper readers give the corresponding source
  notation and numbering. See `README.md` for their entry points.
-/
