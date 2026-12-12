module

public import CatLib.TwoCategory.Pointed

/-! # Pointed and group-theoretical fusion 2-categories

The [proof guide](PointedHigher.md) gives the scope of each construction,
including the distinction between the invertible skeleton, graded
completion and flux presentation.
-/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## 101. Johnson-Freyd and Yu · invertible simple objects -/

#check GradedTwoVect.bicategory
#check GradedTwoVect.eval
#check GradedTwoVect.matrixEquivalence
#check GradedTwoVect.equivalent_iff
#check GradedTwoVect.components
#check GradedTwoVect.simple_iff_delta
#check GradedTwoVect.loopEquivalence
#check GradedTwoVect.isZero_of_ne
#check GradedTwoVect.decomposition
#check GradedTwoVect.finiteSemisimple_iff
#check GradedTwoVect.reindexEquivalence
#check GradedTwoVect.convolution
#check GradedTwoVect.fibreDirectSum
#check GradedTwoVect.rank_convolution
#check GradedTwoVect.convolution_delta
#check GradedTwoVect.simple_inverse
#check GradedTwoVect.simple_iff_invertible
#check GradedTwoVect.convolutionFunctor
#check GradedTwoVect.convolutionIdentity
#check GradedTwoVect.convolutionComposite
#check GradedTwoVect.convolutionBilinear
#check GradedTwoVect.regular_generates

/-! ## 102. Elgueta · representations of 2-groups -/

#check Pointed.WeakAction
#check Pointed.GroupAction
#check Pointed.TwoGroupAction
#check Pointed.scalarAction
#check Pointed.scalar_equivalent_iff
#check Pointed.groupAction
#check Pointed.group_equivalent_iff
#check Pointed.lineCoefficient
#check Pointed.group_onHom
#check Pointed.scalar_onHom
#check Pointed.WeakAction.actEquivalence
#check Pointed.WeakAction.actMul
#check Pointed.WeakAction.intertwine
#check Pointed.WeakAction.modification
#check Pointed.WeakAction.comparison
#check Pointed.WeakAction.deloop
#check Pointed.WeakAction.strong
#check Pointed.WeakAction.onIntertwiners
#check Pointed.WeakAction.recover
#check Pointed.WeakAction.strongRecover
#check Pointed.Rep.simple_iff
#check Pointed.Rep.induce
#check Pointed.Rep.simple_induce
#check Pointed.Rep.stabilizer
#check Pointed.Rep.cosets
#check Pointed.Rep.exists_induction
#check Pointed.Rep.exists_induced_of_simple
#check Pointed.Rep.intertwiners

/-! ## 103. Kong, Tian and Zhou · centralizer blocks and transgression -/

#check Pointed.loop
#check Pointed.loop_cocycle
#check Pointed.loop_coboundary
#check Pointed.transgress_apply
#check Pointed.transgress_cocycle
#check Pointed.transgress_normalized
#check Pointed.transgress_gauge
#check Pointed.onClasses_apply
#check Pointed.torus_cocycle
#check Pointed.mapFour_torus
#check Pointed.HigherDouble
#check Pointed.evaluate
#check Pointed.coefficient_equivalence
#check Pointed.line_equivalence
#check Pointed.lineClassification
#check Pointed.stabilizer_iff
#check Pointed.orbit_iff
#check Pointed.Orbit.prism
#check Pointed.Orbit.coherent_induce
#check Pointed.Orbit.restrict_induce
#check Pointed.Orbit.gauge_iff
#check Pointed.Orbit.classification
#check Pointed.Binary.cup_cocycle
#check Pointed.Binary.twist_nontrivial
#check Pointed.Binary.phase_nontrivial
#check Pointed.Binary.closed_form
#check Pointed.Binary.class_ne_zero
#check Pointed.Binary.stabilizers
#check Pointed.Binary.table
#check Pointed.Symmetric.table
#check Pointed.Symmetric.orders
#check Pointed.Examples.cyclicDouble
#check Pointed.Examples.kleinDouble
#check Pointed.Examples.permutationDouble
#check Pointed.FluxAlgebra.modular
#check Pointed.FluxAlgebra.algebra
#check Pointed.FluxAlgebra.connected
#check Pointed.FluxAlgebra.braiding
#check Pointed.FluxAlgebra.identification
#check Pointed.FluxAlgebra.separable
#check Pointed.FluxAlgebra.nondegenerate
#check Pointed.FluxAlgebra.loopsVec
#check Pointed.FluxAlgebra.biequivalence_iff

/-! ## 104. Décoppet and Yu · subgroup algebras and group-theoretical duals -/

#check Pointed.Pentagon.pentagonator
#check Pointed.Pentagon.coherent_iff
#check Pointed.Pentagon.normalized_representative
#check Pointed.Pentagon.MonoidalBiequivalence.ofCoboundary
#check Pointed.Pentagon.classification
#check Pointed.Pentagon.classification_cochains
#check Pointed.Pentagon.gaugeClasses
#check Pointed.Pentagon.Trivialization.inclusionEquiv
#check Pointed.Pentagon.trivialization_iff
#check Pointed.Pentagon.subgroupClasses
#check Pointed.Rep.loops
#check Pointed.Rep.equivalent_iff_morita
#check Pointed.Rep.conjugate_morita_iff
#check Pointed.Rep.embedding
#check Pointed.Rep.locallyEquivalent
#check Pointed.Rep.reconstruction
#check Pointed.Boundary.inside
#check Pointed.Boundary.associative
#check Pointed.Boundary.sector
#check Pointed.Boundary.simple
#check Pointed.Boundary.rank
#check Pointed.Boundary.transport
#check Pointed.Boundary.condensate
#check Pointed.Boundary.lagrangian
#check Pointed.Binary.boundary
#check Pointed.Binary.boundary_iff
#check Pointed.Walls.lifts
#check Pointed.Walls.transport
#check Pointed.Walls.permutationWall
#check Pointed.Walls.permutation_transport
#check Pointed.Examples.diagonal_scalar
#check Pointed.Examples.simple_sectors
#check Pointed.Examples.ranks
#check Pointed.Examples.lagrangians
