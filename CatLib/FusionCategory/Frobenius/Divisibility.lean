/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:51:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AllDegreeGrading
public import CatLib.FusionCategory.Frobenius.CenterInputs
public import CatLib.FusionCategory.Frobenius.CentralNormCenter
public import CatLib.FusionCategory.Frobenius.CentralNormFunctor
public import CatLib.FusionCategory.Frobenius.CentralNormIsometry
public import CatLib.FusionCategory.Frobenius.CentralNormTrace
public import CatLib.FusionCategory.Frobenius.Corollary13
public import CatLib.FusionCategory.Frobenius.CutWeights
public import CatLib.FusionCategory.Frobenius.CyclicExample
public import CatLib.FusionCategory.Frobenius.DiagonalCharacters
public import CatLib.FusionCategory.Frobenius.DiagonalMonomials
public import CatLib.FusionCategory.Frobenius.DiskTrees
public import CatLib.FusionCategory.Frobenius.FiniteGeometry
public import CatLib.FusionCategory.Frobenius.IntervalCycles
public import CatLib.FusionCategory.Frobenius.Isaacs
public import CatLib.FusionCategory.Frobenius.LocalAdjoint
public import CatLib.FusionCategory.Frobenius.LocalAdjointIndex
public import CatLib.FusionCategory.Frobenius.LocalAdjointKernel
public import CatLib.FusionCategory.Frobenius.LocalBar
public import CatLib.FusionCategory.Frobenius.LocalBlockSymmetry
public import CatLib.FusionCategory.Frobenius.LocalChains
public import CatLib.FusionCategory.Frobenius.LocalMatrices
public import CatLib.FusionCategory.Frobenius.LocalNilpotence
public import CatLib.FusionCategory.Frobenius.LocalSymmetry
public import CatLib.FusionCategory.Frobenius.LocalTraceBounds
public import CatLib.FusionCategory.Frobenius.LocalizedPeriod
public import CatLib.FusionCategory.Frobenius.MeridianContraction
public import CatLib.FusionCategory.Frobenius.OddTensor
public import CatLib.FusionCategory.Frobenius.OrderedTests
public import CatLib.FusionCategory.Frobenius.ParityResults
public import CatLib.FusionCategory.Frobenius.PeriodMatch
public import CatLib.FusionCategory.Frobenius.PerturbationMoments
public import CatLib.FusionCategory.Frobenius.RankThreeDivisibility
public import CatLib.FusionCategory.Frobenius.ReflectionModel
public import CatLib.FusionCategory.Frobenius.RemainingCenters
public import CatLib.FusionCategory.Frobenius.TowerObstruction
public import CatLib.FusionCategory.Frobenius.TraceCriteria
public import CatLib.FusionCategory.Frobenius.UniformBraidLattice
public import CatLib.FusionCategory.Frobenius.WordCovers
public import CatLib.NumberTheory.UltrametricDeterminant

/-! # Frobenius divisibility in complex fusion categories

* `Frobenius.Divisibility` is the intrinsic assertion of Theorem 1.1
  of Burciu, Palcoux and Shen (v4).
* `Frobenius.divisibility_of_braided` and `Frobenius.divisibility_of_pointed`
  establish special cases.
* `Frobenius.divisibility_of_nilpotent` proves the result by successive
  adjoint orbits. More locally, `Frobenius.LocalChain.local_multiple`
  proves that the dimension of ⟨X ⊗ Xᘁ⟩ is a natural number multiple of
  the squared norm of X when either local subcategory is nilpotent.
  `Frobenius.divisibility_of_nilpotent_sides` allows the side to vary with X.
* `Frobenius.divisibility_of_stable_orbits` reduces the remaining arithmetic
  to nonconstant orbits of the terminal adjoint subcategory.
  `Frobenius.Tower.Obstruction.failure_complex` exhibits the limitation
  of the eigenvector argument on abstract fusion rings.
  `Frobenius.divisibility_of_rank_three` uses the categorical classification
  to prove the result for every complex fusion category of rank three.
* `Frobenius.divisibility_of_exceptional_traces` reduces the general case
  to a single central generator at finitely many places per spherical
  category and pivot.
* `Frobenius.Palcoux.divisibility_of_references` uses Proposition 4.1 and the
  marked trace estimate with the four geometric hypotheses. The separate
  `central_bounds_of_references` also gives the power bounds.
* `Frobenius.LocalChain.proposition91` gives the adjoint-subcategory result in §9.1.
  `Frobenius.Palcoux.theorem12_of_references` uses the constructions in §§9.2–9.3.
  `Frobenius.Palcoux.corollary92` proves the equivalence in §9.3.
* `Frobenius.Local.theorem1_4_of_references` and
  `Frobenius.Palcoux.corollary102_of_references` give the local results in §10.

The source reader is `papers.P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility.Main`.
-/
