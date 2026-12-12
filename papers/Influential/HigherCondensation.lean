module

public import CatLib.TwoCategory.HigherCondensation

/-! # Higher anyon condensation

See the [guide](HigherCondensation.md) for the scope of the
local module comparison, loop calculations and ordered models.
-/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## 99. Davydov and Nikshych · braided module categories -/

#check TwoVect.rightPresentation
#check TwoVect.ActionIso.induced_left
#check TwoVect.ActionIso.laws_iff
#check TwoVect.actionBraidingEquiv
#check TwoVect.BraidedModCat.bicategory
#check TwoVect.BraidedModCat.forgetFullyFaithful
#check TwoVect.BraidedModCat.regularBraiding
#check TwoVect.BraidedModCat.regular_σ
#check TwoVect.ActionIso.laws_of_jointly_faithful
#check TwoVect.ActionIso.pullback_laws
#check TwoVect.BraidedModCat.liftEquivalence
#check TwoVect.BraidedModCat.orbitEquiv
#check TwoVect.BraidedModCat.orbitEquiv_eq
#check TwoVect.BraidedModCat.regularHom
#check TwoVect.BraidedModCat.regularLoops
#check TwoVect.BraidedModCat.simpleLoops
#check TwoVect.BraidedModCat.symmetricLabels

/-! ## 100. Décoppet and Xu · local modules and boundaries -/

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
