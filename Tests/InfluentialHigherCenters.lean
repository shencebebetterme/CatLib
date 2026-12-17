/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:12:40 +08:00
-/
import papers.P1995_Baez_Neuchl_BraidedMonoidal2Categories.Main
import papers.P2011_Gurski_LoopSpacesAndCoherence.Main
import papers.P2011_Schappi_FormalTannakaDuality.Main
import papers.P20221109_Decoppet_DrinfeldCenters.Main
import papers.P20210531_JohnsonFreyd_Reutter_MinimalNondegenerateExtensions.Main

open CategoryTheory CatLib CatLib.TwoCategory

section
open HigherCenter
variable {G H K P : Type*} [Group G] [Group H] [AddCommGroup K]

example (r : H →* G) (X : Relative r K) :
    (relativeComparison r K).functor.obj ((toEnd r).obj X) = X :=
  centerRoundTrip r X

example (B : Bitorsor G H P) (p : P) (X Y : Z₁ G K) :
    let F := (B.braidedCenters p K).equiv.functor
    Centralizes (F.obj X) (F.obj Y) ↔ Centralizes X Y :=
  transport_centralizes (B.iso p) X Y

end

section
open Pairing
variable {A P : Type*} [AddCommGroup A] [AddCommGroup P] [Finite A] [Finite P]

example (χ : Table A P) (h : Nondegenerate χ) (S : AddSubgroup A) :
    centralizer χ (centralizer (transpose χ) S) = S :=
  doubleCentralizer χ h S

end

#print axioms HigherCenter.Point.scalars
#print axioms HigherCenter.halfBraiding
#print axioms HigherCenter.halfHexagon_pentagon
#print axioms HigherCenter.ambientEquiv
#print axioms HigherCenter.centerClassification
#print axioms HigherCenter.Normalized.homEquivalence
#print axioms HigherCenter.centralSquare_compare
#print axioms HigherCenter.centralSquare_modification
#print axioms HigherCenter.commutator_invariant
#print axioms HigherCenter.crossing
#print axioms HigherCenter.hexagons
#print axioms HigherCenter.coherent
#print axioms HigherCenter.braiding
#print axioms HigherCenter.normalized
#print axioms HigherCenter.transparent_iff
#print axioms HigherCenter.no_syllepsis
#print axioms Gray.Braiding.half
#print axioms Gray.Braiding.half_normalized
#print axioms Gray.Braiding.centralFullyFaithful
#print axioms Gray.CrossingEquivalence.component
#print axioms Gray.Crossing.Hexagons.splitFirst
#print axioms Gray.Crossing.Hexagons.mixedExchange
#print axioms Gray.Braiding.yangBaxter_eq
#print axioms Gray.Crossing.mate_slide
#print axioms Gray.CrossingEquivalence.existsUnique_comparison
#print axioms Gray.Braiding.mateR_natural
#print axioms Gray.Braiding.mateS_natural
#print axioms Gray.Braiding.reverse_reverse
#print axioms Gray.Ordered.braiding_iff
#print axioms Gray.Crossing.Cancellation.cancelR
#print axioms Gray.Crossing.Cancellation.cancelS
#print axioms Gray.Syllepsis.reverse
#print axioms Gray.Syllepsis.inverseIso
#print axioms Gray.triple_iff_triangle
#print axioms Gray.Symmetry.component
#print axioms Gray.Symmetry.ofTriangle
#print axioms Gray.Ordered.symmetryOfComm
#print axioms Gray.Syllepsis.transparent
#print axioms HigherCenter.moduleCoordinates
#print axioms HigherCenter.mapCoordinates
#print axioms HigherCenter.modification_iff
#print axioms HigherCenter.prism
#print axioms HigherCenter.modificationEquiv
#print axioms HigherCenter.relativeComparison
#print axioms HigherCenter.centerComparison
#print axioms HigherCenter.endRoundTrip
#print axioms HigherCenter.centerRoundTrip
#print axioms HigherCenter.centerToEnd
#print axioms HigherCenter.toEnd_unit
#print axioms HigherCenter.toEnd_tensor
#print axioms HigherCenter.restrict
#print axioms HigherCenter.Bitorsor.iso
#print axioms HigherCenter.Bitorsor.leftBalanced
#print axioms HigherCenter.Bitorsor.rightBalanced
#print axioms HigherCenter.Bitorsor.centers_opposite
#print axioms HigherCenter.Bitorsor.move
#print axioms HigherCenter.transport_inverse
#print axioms HigherCenter.transport_slide_heq
#print axioms HigherCenter.transport_R
#print axioms HigherCenter.transport_S
#print axioms HigherCenter.Bitorsor.braidedCenters
#print axioms HigherCenter.transport_transparent
#print axioms Gray.Ordered.Alg.regularCenter_braided
#print axioms Gray.Ordered.Alg.centerEquivalence_obj_eq_iff
#print axioms Gray.Ordered.Alg.centerOfModuleEquivalence_braided
#print axioms Gray.Ordered.Alg.braidedCenterEquivalence
#print axioms Gray.Ordered.Alg.centerBiequivalence_inverse
#print axioms Pairing.braiding
#print axioms Pairing.normalized
#print axioms Pairing.framedS_eq
#print axioms Pairing.surface_transparent_iff
#print axioms Pairing.particle_transparent_iff
#print axioms Pairing.tripleCentralizer
#print axioms Pairing.doubleCentralizer
#print axioms Pairing.nondegenerate_iff
#print axioms Pairing.reduced_nondegenerate
#print axioms Pairing.characterEquiv
#print axioms Pairing.framedS_factor
#print axioms Pairing.row_orthogonality
#print axioms Pairing.column_orthogonality
#print axioms Pairing.inversion
#print axioms Pairing.factorization_iff
#print axioms Pairing.complement_nondegenerate
#print axioms Pairing.matrix_kronecker
#print axioms HigherCenter.transparent_label
#print axioms HigherCenter.transparent_iff_equivalent_unit
#print axioms HigherCenter.particleEquiv
#print axioms HigherCenter.doubleSlide_eq_framedS
#print axioms HigherCenter.complex_transparent_iff
#print axioms Gray.Braiding.loop_symmetry_of_braiding
#print axioms Gray.BraidedFusion.omega
#print axioms Gray.BraidedFusion.omega_sMatrix_rank
#print axioms Gray.BraidedFusion.omega_modular_iff_vec
#print axioms Gray.BraidedFusion.canonical_modular_iff
#print axioms Gray.IsFusion.no_braiding_of_nondegenerate_loops
