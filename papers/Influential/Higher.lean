module

public import CatLib.TwoCategory

/-! # Bicategories and fusion 2-categories

The [guide](Higher.md) specifies the results and their scope.
The [clients](../../Tests/InfluentialHigher.lean) use the public import.
-/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## 81. Bénabou · monoidal categories as bicategories -/
#check MonoidalSingleObj.endMonoidalStarFunctorEquivalence
#check singlePairing
#check single_hasAdjoints_iff
#check singleLocallyFinite

/-! ## 82. Kelly and Street · pasting mates -/
#check Bicategory.mateEquiv_hcomp
#check Bicategory.mateEquiv_vcomp
#check rightAdjointIso_trans
#check horizontal_comp
#check mateLinearEquiv

/-! ## 83. Leinster · Yoneda and strictification -/
#check Yoneda.equivalence
#check Yoneda.locallyEquivalent
#check Biuniversal.uniqueCell
#check Biuniversal.unique
#check strictPseudofunctors
#check strictification_strict
#check strictification

/-! ## 84. Elgueta · matrices for 2-vector spaces -/
#check TwoVect.components
#check TwoVect.matrixEquivalence
#check TwoVect.rank_hom
#check TwoVect.equivalent_iff_rank_eq
#check TwoVect.copies_vect_iff
#check TwoVect.decomposition
#check TwoVect.tensorHomEquivalence

/-! ## 85. Chen · separability and the forgetful counit -/
#check MonadSeparation.counitSection_counit
#check MonadSeparation.algebraSplitting
#check SeparableMonad.splittingInCat
#check SeparableMonad.separable_iff_splits_in_cat

/-! ## 86. Gaiotto and Johnson-Freyd · condensations in dimension two -/
#check coassoc_of_frobenius
#check Condensation.comp
#check Condensation.toCondensationMonad
#check Condensation.splitting
#check IsCondensationComplete.separable_iff_splits

/-! ## 87. Douglas and Reutter · simple objects, components and loops -/
#check end_isMultifusion
#check simple_iff_end_fusion
#check comp_ne_zero
#check componentSetoid
#check Gray.IsMultifusion.omega
#check Gray.IsFusion.omega
#check Gray.IsFusion.unit_generates
#check Gray.IsFusion.stronglyFusion_iff_rank_one
#check Gray.IsStronglyFusion.omegaEquivalenceSmall
#check Comparison.exists_reconstruction
#check Gray.IsFusion.reconstruction

/-! ## 88. Décoppet · generators and module categories -/
#check DirectSum.condensation
#check exists_multifusion_generator
#check simple_generates
#check TwoVect.generates_iff_rank_pos
#check ModCat.regularEnd
#check ModCat.locallyFiniteSemisimple
#check ModCat.exists_algebra_presentation
#check ModCat.regular_condenses
#check ModCat.regular_generates
#check ModCat.connected
#check ModCat.condensationEmbedding
#check ModCat.orbitIso
#check Comparison.locallyEquivalent
#check Comparison.reconstruction

/-! ## 89. Joyal and Kock · the braiding on endomorphisms of the unit -/
#check Gray.UnitTensor.braided
#check Gray.UnitTensor.braiding_eq
#check Gray.MonoidStructure.braided

/-! ## 90. Cheng and Gurski · double degeneracy and braided categories -/
#check Gray.Braided.unitTensor
#check Gray.Braided.coherent
#check Gray.Braided.crossing_eq
#check Gray.Braided.comparisonBraided
