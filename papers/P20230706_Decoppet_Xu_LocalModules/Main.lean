/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Local.Adjoints
public import CatLib.TwoCategory.Local.Boundary
public import CatLib.TwoCategory.Local.Connected
public import CatLib.TwoCategory.Local.Decomposition
public import CatLib.TwoCategory.Local.Descent
public import CatLib.TwoCategory.Local.Equations
public import CatLib.TwoCategory.Local.Examples
public import CatLib.TwoCategory.Local.Finite
public import CatLib.TwoCategory.Local.Forget
public import CatLib.TwoCategory.Local.Gray.Adjunction
public import CatLib.TwoCategory.Local.Gray.Bicategory
public import CatLib.TwoCategory.Local.Gray.Bimodule
public import CatLib.TwoCategory.Local.Gray.ComposeMap
public import CatLib.TwoCategory.Local.Gray.Composition
public import CatLib.TwoCategory.Local.Gray.Equivalence
public import CatLib.TwoCategory.Local.Gray.Etale
public import CatLib.TwoCategory.Local.Gray.Identity
public import CatLib.TwoCategory.Local.Gray.Module
public import CatLib.TwoCategory.Local.Gray.Right
public import CatLib.TwoCategory.Local.Gray.Semisimple
public import CatLib.TwoCategory.Local.Gray.Separable
public import CatLib.TwoCategory.Local.Gray.Unit
public import CatLib.TwoCategory.Local.Gray.UnitAction
public import CatLib.TwoCategory.Local.Lagrangian
public import CatLib.TwoCategory.Local.Modularity
public import CatLib.TwoCategory.Local.Ordered.Actions
public import CatLib.TwoCategory.Local.Ordered.Basic
public import CatLib.TwoCategory.Local.Ordered.Center
public import CatLib.TwoCategory.Local.Ordered.Interfaces
public import CatLib.TwoCategory.Local.Ordered.Monoidal
public import CatLib.TwoCategory.Local.Ordered.Morita
public import CatLib.TwoCategory.Local.Ordered.Quotient
public import CatLib.TwoCategory.Local.Ordered.Right
public import CatLib.TwoCategory.Local.Ordered.Separable
public import CatLib.TwoCategory.Local.Ordered.Successive
public import CatLib.TwoCategory.Local.Ordered.Tensor
public import CatLib.TwoCategory.Local.Ordered.Terminal
public import CatLib.TwoCategory.Local.Product
public import CatLib.TwoCategory.Local.Rank
public import CatLib.TwoCategory.Local.RankComparison
public import CatLib.TwoCategory.Local.Recognition
public import CatLib.TwoCategory.Local.Resize
public import CatLib.TwoCategory.Local.Semisimple
public import CatLib.TwoCategory.Local.Splitting
public import CatLib.TwoCategory.Local.TrivialComponent
public import CatLib.TwoCategory.Local.TwoVect.Comparison
public import CatLib.TwoCategory.Local.TwoVect.Examples
public import CatLib.TwoCategory.Local.TwoVect.Finite
public import CatLib.TwoCategory.Local.TwoVect.Holonomy
public import CatLib.TwoCategory.Local.TwoVect.InternalSplitting
public import CatLib.TwoCategory.Local.TwoVect.InternalSums
public import CatLib.TwoCategory.Local.TwoVect.Lineator
public import CatLib.TwoCategory.Local.TwoVect.Sums
public import CatLib.TwoCategory.Local.Vacuum
public import CatLib.TwoCategory.Modules.Decomposition
public import CatLib.TwoCategory.Modules.Sums

/-! # Local Modules in Braided Monoidal 2-Categories

Thibault D. Décoppet and Hao Xu (2023). [Source](https://arxiv.org/abs/2307.02843)

Construct the Gray local 2-category and prove that, for braided fusion input, connectedness and Müger nondegeneracy characterize an underlying biequivalence with 2Vect.

[Paper 100 · scope and proofs](../../docs/papers/HigherCondensation.md#p100)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Gray.Algebra.regularRight
#check Gray.Algebra.unitBraided
#check Gray.Algebra.regularBimodule
#check Gray.Algebra.Bimodule.Map.left
#check Gray.Algebra.Bimodule.forget
#check Gray.Algebra.Outer.square
#check Gray.Algebra.Outer.multiplication
#check Gray.Algebra.Separable.splitEpi
#check Gray.Algebra.Separable.toCondensation
#check Gray.Algebra.LocalModule.liftSeparable
#check Gray.Algebra.Etale.condense
#check Gray.Algebra.Etale.sylleptic
#check Gray.Algebra.Etale.ofThin
#check Gray.Algebra.UnitAction.localModule
#check Gray.Algebra.RightModule.Map.comp
#check Gray.Algebra.RightModule.Holonomy.compatible_id_iff
#check Gray.Algebra.RightModule.Holonomy.compatible_comp
#check Gray.Algebra.Module.bicategory
#check Gray.Algebra.Module.strict
#check Gray.Algebra.Module.compatible_adjunction
#check Gray.Algebra.LocalModule.bicategory
#check Gray.Algebra.LocalModule.strict
#check Gray.Algebra.LocalModule.forgetFullyFaithful
#check Gray.Algebra.LocalModule.liftLeft
#check Gray.Algebra.LocalModule.liftRight
#check Gray.Algebra.LocalModule.equivalenceEquiv
#check Gray.Algebra.LocalModule.isEquivalence_iff
#check Gray.Algebra.LocalModule.simpleEquiv
#check Gray.Algebra.LocalModule.locallyFiniteSemisimple
#check Gray.Algebra.LocalModule.simpleObject_iff
#check Gray.Algebra.LocalModule.localEnd
#check Gray.Algebra.LocalModule.localEndFusion
#check TwoVect.InternalModule.holonomyEquiv
#check TwoVect.LocalModule.globalPreserves_iff
#check TwoVect.AlgebraObject.localBiequivalence
#check TwoVect.AlgebraObject.regularLocal
#check TwoVect.AlgebraObject.regularLocal_app
#check TwoVect.LocalModule.locallyFiniteSemisimple
#check TwoVect.LocalModule.hasAdjoints
#check TwoVect.LocalModule.simple_regular_iff
#check TwoVect.LocalModule.regularFusion
#check Local.equal_on_summands
#check TwoVect.BraidedModCat.simpleEquiv
#check TwoVect.BraidedModCat.preserves_mate
#check TwoVect.BraidedModCat.leftAdjointData
#check TwoVect.BraidedModCat.rightAdjointData
#check TwoVect.ActionIso.descend_laws
#check TwoVect.BraidedModCat.liftSplitting
#check TwoVect.BraidedModCat.condensationComplete
#check ModCat.directSum
#check ModCat.hasSimpleDecompositions
#check TwoVect.BraidedModCat.Product.jointlyFull
#check TwoVect.BraidedModCat.liftDirectSum
#check TwoVect.BraidedModCat.finiteSums
#check TwoVect.BraidedModCat.simpleDecompositions
#check TwoVect.BraidedModCat.finiteSemisimple_iff_cover
#check TwoVect.BraidedModCat.finiteSemisimple_iff
#check TwoVect.BraidedModCat.finiteSemisimple_of_splittings
#check TwoVect.BraidedModCat.linked_iff
#check TwoVect.BraidedModCat.connected_iff
#check TwoVect.BraidedModCat.regular_generates
#check TwoVect.BraidedModCat.reconstruction
#check CondensationMonad.Splitting.changeTarget
#check TwoVect.LocalModule.hasFiniteSums
#check TwoVect.LocalModule.hasSimpleDecompositions
#check TwoVect.LocalModule.finiteSimpleObjects_iff
#check TwoVect.LocalModule.condensationComplete
#check TwoVect.LocalModule.finiteSemisimple_iff
#check TwoVect.BraidedModCat.regularSymmetric
#check TwoVect.BraidedModCat.rankOne_iff
#check TwoVect.BraidedModCat.loopsVec_iff
#check TwoVect.LocalModule.regularLoops
#check TwoVect.LocalModule.rankOne_iff
#check TwoVect.LocalModule.nondegenerate_of_biequivalence
#check Linked.equivalent_of_rank_one
#check Connected.finiteSimpleObjects_of_rank_one
#check connected_of_biequivalence_twoVect
#check ModCat.forget_full
#check ModCat.forget_isEquivalence
#check TwoVect.Resize.pseudofunctor
#check TwoVect.simpleClassPiEquiv
#check TwoVect.card_simpleClass_fin
#check Comparison.local_toTwoVect
#check Comparison.twoVectOfGenerator
#check Comparison.twoVectOfConnected
#check TwoVect.BraidedModCat.biequivalence_iff
#check TwoVect.LocalModule.trivialization
#check TwoVect.LocalModule.biequivalence_iff
#check TwoVect.LocalModule.regularToVec
#check TwoVect.LocalModule.finiteSemisimple_of_connected
#check TwoVect.BraidedModCat.modular_iff_loopsVec
#check TwoVect.BraidedModCat.fibonacciLoops
#check TwoVect.BraidedModCat.super_no_biequivalence
#check Gray.Ordered.Alg.rightBiequivalence
#check Gray.Ordered.Alg.interfacesWatts
#check Gray.Ordered.Alg.Relative.universal
#check Gray.Ordered.Alg.Relative.mappedIsColimit
#check Gray.Ordered.Alg.multiplicationEquivalence
#check Gray.Ordered.Alg.separable
#check Gray.Ordered.Alg.Local.holonomyEquiv
#check Gray.Ordered.Alg.Local.tensorUniversal
#check Gray.Ordered.Alg.Local.underlying_cross
#check Gray.Ordered.Alg.Local.induction_braided
#check Gray.Ordered.Alg.Local.hasDuals
#check Gray.Ordered.Alg.successiveBraided
#check Gray.Ordered.Alg.successive_induction
#check Gray.Ordered.Alg.Local.centerBraided
#check Gray.Ordered.Alg.Local.morita_iff_eq
#check Gray.Ordered.Alg.CondensedCenter.interfaces
#check Gray.Ordered.Alg.CondensedCenter.braided
#check Gray.Ordered.Alg.quotientBraided
#check Gray.Ordered.Alg.dual_iff_coset
#check Gray.Ordered.Alg.interfaceCosets
#check Gray.Ordered.Alg.morita_iff_conjugate
#check Gray.Ordered.Alg.Local.boundary_unique
#check Gray.Ordered.Alg.whole_terminal
#check Gray.Ordered.Alg.not_simple_identity
