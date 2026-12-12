module

public import CatLib.TwoCategory.HigherCenters

/-! # Higher centers and braidings

The [guide](HigherCenters.md) distinguishes the general Gray coherence
results from the scalar, ordered and pointed examples.
-/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## 94. Baez and Neuchl · half-braidings and the braided center -/

#check HigherCenter.Point.scalars
#check HigherCenter.halfBraiding
#check HigherCenter.halfHexagon_pentagon
#check HigherCenter.ambientEquiv
#check HigherCenter.centerClassification
#check HigherCenter.Normalized.homEquivalence
#check HigherCenter.centralSquare_compare
#check HigherCenter.centralSquare_modification
#check HigherCenter.commutator_invariant
#check HigherCenter.crossing
#check HigherCenter.hexagons
#check HigherCenter.coherent
#check HigherCenter.braiding
#check HigherCenter.normalized
#check HigherCenter.transparent_iff
#check HigherCenter.no_syllepsis
#check Gray.Braiding.half
#check Gray.Braiding.half_normalized
#check Gray.Braiding.centralFullyFaithful

/-! ## 95. Gurski · higher braiding coherence -/

#check Gray.CrossingEquivalence.component
#check Gray.Crossing.Hexagons.splitFirst
#check Gray.Crossing.Hexagons.mixedExchange
#check Gray.Braiding.yangBaxter_eq
#check Gray.Crossing.mate_slide
#check Gray.CrossingEquivalence.existsUnique_comparison
#check Gray.Braiding.mateR_natural
#check Gray.Braiding.mateS_natural
#check Gray.Braiding.reverse_reverse
#check Gray.Ordered.braiding_iff

/-! ## 96. Schäppi · sylleptic and symmetric Gray monoids -/

#check Gray.Crossing.Cancellation.cancelR
#check Gray.Crossing.Cancellation.cancelS
#check Gray.Syllepsis.reverse
#check Gray.Syllepsis.inverseIso
#check Gray.triple_iff_triangle
#check Gray.Symmetry.component
#check Gray.Symmetry.ofTriangle
#check Gray.Ordered.symmetryOfComm
#check Gray.Syllepsis.transparent

/-! ## 97. Décoppet · the endofunctor comparison and braided Morita invariance -/

#check HigherCenter.moduleCoordinates
#check HigherCenter.mapCoordinates
#check HigherCenter.modification_iff
#check HigherCenter.prism
#check HigherCenter.modificationEquiv
#check HigherCenter.relativeComparison
#check HigherCenter.centerComparison
#check HigherCenter.endRoundTrip
#check HigherCenter.centerRoundTrip
#check HigherCenter.centerToEnd
#check HigherCenter.toEnd_unit
#check HigherCenter.toEnd_tensor
#check HigherCenter.restrict
#check HigherCenter.Bitorsor.iso
#check HigherCenter.Bitorsor.leftBalanced
#check HigherCenter.Bitorsor.rightBalanced
#check HigherCenter.Bitorsor.centers_opposite
#check HigherCenter.Bitorsor.move
#check HigherCenter.transport_inverse
#check HigherCenter.transport_slide_heq
#check HigherCenter.transport_R
#check HigherCenter.transport_S
#check HigherCenter.Bitorsor.braidedCenters
#check HigherCenter.transport_transparent
#check Gray.Ordered.Alg.regularCenter_braided
#check Gray.Ordered.Alg.centerEquivalence_obj_eq_iff
#check Gray.Ordered.Alg.centerOfModuleEquivalence_braided
#check Gray.Ordered.Alg.braidedCenterEquivalence
#check Gray.Ordered.Alg.centerBiequivalence_inverse

/-! ## 98. Johnson-Freyd and Reutter · the framed pairing -/

#check Pairing.braiding
#check Pairing.normalized
#check Pairing.framedS_eq
#check Pairing.surface_transparent_iff
#check Pairing.particle_transparent_iff
#check Pairing.tripleCentralizer
#check Pairing.doubleCentralizer
#check Pairing.nondegenerate_iff
#check Pairing.reduced_nondegenerate
#check Pairing.characterEquiv
#check Pairing.framedS_factor
#check Pairing.row_orthogonality
#check Pairing.column_orthogonality
#check Pairing.inversion
#check Pairing.factorization_iff
#check Pairing.complement_nondegenerate
#check Pairing.matrix_kronecker
#check HigherCenter.transparent_label
#check HigherCenter.transparent_iff_equivalent_unit
#check HigherCenter.particleEquiv
#check HigherCenter.doubleSlide_eq_framedS
#check HigherCenter.complex_transparent_iff
#check Gray.Braiding.loop_symmetry_of_braiding
#check Gray.BraidedFusion.omega
#check Gray.BraidedFusion.omega_sMatrix_rank
#check Gray.BraidedFusion.omega_modular_iff_vec
#check Gray.BraidedFusion.canonical_modular_iff
#check Gray.IsFusion.no_braiding_of_nondegenerate_loops
