/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:00:23 +08:00
-/
import papers.P20201015_JohnsonFreyd_Yu_GrouplikeFusion2Categories.Main
import papers.P2004_Elgueta_RepresentationsOf2Groups.Main
import papers.P2019_Kong_Tian_Zhou_DijkgraafWittenCenter.Main
import papers.P20230613_Decoppet_Yu_Fiber2Functors.Main

/-! # Applying the pointed higher models

Test the difference between a bulk boundary and a stabilizer in one
flux block. The underlying group of the first computation is fixed
throughout, while the flux changes.
-/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory

namespace PointedHigherTests
open Pointed Pointed.Binary

theorem class_counts :
    Nat.card (ConjClasses Bit) = 2 ∧ Nat.card (ConjClasses Klein) = 4 ∧
      Nat.card (ConjClasses Pointed.Symmetric.S₃) = 3 := by
  rw [← Nat.card_congr (abelian Bit).classes, ← Nat.card_congr (abelian Klein).classes,
    ← Nat.card_congr Pointed.Symmetric.table.classes, Nat.card_fin,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- The whole centralizer is admissible for the vacuum block. -/
theorem vacuum_full :
    ∃ p, IsSubgroupAlgebraCochain (transgress (twist ℂ) 1) ⊤ p := by
  refine ⟨fun _ _ => 1, ?_⟩
  intro x y z
  simp [vacuum (normalized ℂ)]

/-- The same full stabilizer fails in the sector of the first generator. -/
theorem flux_not_full :
    ¬ ∃ p, IsSubgroupAlgebraCochain (transgress (twist ℂ) e₁) ⊤ p := by
  intro e
  have h := (admissible_iff ℂ e₁ ⊤).mp e
  let a : Stab e₁ := ⟨e₂, Subgroup.mem_centralizer_singleton_iff.mpr (mul_comm ..)⟩
  have f : allowed e₁ e₂ = true := h ⟨a, trivial⟩
  exact (by decide : allowed e₁ e₂ ≠ true) f

/-- The diagonal sector determines coherent transport at every pair of
orbit labels. -/
example : Orbit.Coherent id (twist ℂ)
    (Orbit.induce id (twist ℂ) (Boundary.product Examples.pair Examples.diagonalBoundary)) :=
  Boundary.transport Examples.pair Examples.diagonalBoundary (cocycle ℂ) id

example : IsLagrangianAlgebra ℂ Examples.transpositionAlgebra.X := Examples.lagrangians.2.2

/-- The transposition and three-cycle fluxes give different simples. -/
theorem different_grades :
    ¬ Nonempty (Bicategory.Equivalence
      (GradedTwoVect.delta ℂ Pointed.Symmetric.t)
      (GradedTwoVect.delta ℂ Pointed.Symmetric.c)) := by
  rw [GradedTwoVect.delta_equivalent_iff]
  decide

/-- Each chosen group has an actual bicategory of flux sectors. -/
example : Bicategory Examples.cyclicDouble := inferInstance
example : Bicategory Examples.kleinDouble := inferInstance
example : Bicategory Examples.permutationDouble := inferInstance

end PointedHigherTests

#print axioms PointedHigherTests.class_counts
#print axioms PointedHigherTests.vacuum_full
#print axioms PointedHigherTests.flux_not_full
#print axioms PointedHigherTests.different_grades

#print axioms GradedTwoVect.bicategory
#print axioms GradedTwoVect.eval
#print axioms GradedTwoVect.matrixEquivalence
#print axioms GradedTwoVect.equivalent_iff
#print axioms GradedTwoVect.components
#print axioms GradedTwoVect.simple_iff_delta
#print axioms GradedTwoVect.loopEquivalence
#print axioms GradedTwoVect.isZero_of_ne
#print axioms GradedTwoVect.decomposition
#print axioms GradedTwoVect.finiteSemisimple_iff
#print axioms GradedTwoVect.reindexEquivalence
#print axioms GradedTwoVect.convolution
#print axioms GradedTwoVect.fibreDirectSum
#print axioms GradedTwoVect.rank_convolution
#print axioms GradedTwoVect.convolution_delta
#print axioms GradedTwoVect.simple_inverse
#print axioms GradedTwoVect.simple_iff_invertible
#print axioms GradedTwoVect.convolutionFunctor
#print axioms GradedTwoVect.convolutionIdentity
#print axioms GradedTwoVect.convolutionComposite
#print axioms GradedTwoVect.convolutionBilinear
#print axioms GradedTwoVect.regular_generates
#print axioms Pointed.WeakAction
#print axioms Pointed.GroupAction
#print axioms Pointed.TwoGroupAction
#print axioms Pointed.scalarAction
#print axioms Pointed.scalar_equivalent_iff
#print axioms Pointed.groupAction
#print axioms Pointed.group_equivalent_iff
#print axioms Pointed.lineCoefficient
#print axioms Pointed.group_onHom
#print axioms Pointed.scalar_onHom
#print axioms Pointed.WeakAction.actEquivalence
#print axioms Pointed.WeakAction.actMul
#print axioms Pointed.WeakAction.intertwine
#print axioms Pointed.WeakAction.modification
#print axioms Pointed.WeakAction.comparison
#print axioms Pointed.WeakAction.deloop
#print axioms Pointed.WeakAction.strong
#print axioms Pointed.WeakAction.onIntertwiners
#print axioms Pointed.WeakAction.recover
#print axioms Pointed.WeakAction.strongRecover
#print axioms Pointed.Rep.simple_iff
#print axioms Pointed.Rep.induce
#print axioms Pointed.Rep.simple_induce
#print axioms Pointed.Rep.stabilizer
#print axioms Pointed.Rep.cosets
#print axioms Pointed.Rep.exists_induction
#print axioms Pointed.Rep.exists_induced_of_simple
#print axioms Pointed.Rep.intertwiners
#print axioms Pointed.loop
#print axioms Pointed.loop_cocycle
#print axioms Pointed.loop_coboundary
#print axioms Pointed.transgress_apply
#print axioms Pointed.transgress_cocycle
#print axioms Pointed.transgress_normalized
#print axioms Pointed.transgress_gauge
#print axioms Pointed.onClasses_apply
#print axioms Pointed.torus_cocycle
#print axioms Pointed.mapFour_torus
#print axioms Pointed.HigherDouble
#print axioms Pointed.evaluate
#print axioms Pointed.coefficient_equivalence
#print axioms Pointed.line_equivalence
#print axioms Pointed.lineClassification
#print axioms Pointed.stabilizer_iff
#print axioms Pointed.orbit_iff
#print axioms Pointed.Orbit.prism
#print axioms Pointed.Orbit.coherent_induce
#print axioms Pointed.Orbit.restrict_induce
#print axioms Pointed.Orbit.gauge_iff
#print axioms Pointed.Orbit.classification
#print axioms Pointed.Binary.cup_cocycle
#print axioms Pointed.Binary.twist_nontrivial
#print axioms Pointed.Binary.phase_nontrivial
#print axioms Pointed.Binary.closed_form
#print axioms Pointed.Binary.class_ne_zero
#print axioms Pointed.Binary.stabilizers
#print axioms Pointed.Binary.table
#print axioms Pointed.Symmetric.table
#print axioms Pointed.Symmetric.orders
#print axioms Pointed.Examples.cyclicDouble
#print axioms Pointed.Examples.kleinDouble
#print axioms Pointed.Examples.permutationDouble
#print axioms Pointed.FluxAlgebra.modular
#print axioms Pointed.FluxAlgebra.algebra
#print axioms Pointed.FluxAlgebra.connected
#print axioms Pointed.FluxAlgebra.braiding
#print axioms Pointed.FluxAlgebra.identification
#print axioms Pointed.FluxAlgebra.separable
#print axioms Pointed.FluxAlgebra.nondegenerate
#print axioms Pointed.FluxAlgebra.loopsVec
#print axioms Pointed.FluxAlgebra.biequivalence_iff
#print axioms Pointed.Pentagon.pentagonator
#print axioms Pointed.Pentagon.coherent_iff
#print axioms Pointed.Pentagon.normalized_representative
#print axioms Pointed.Pentagon.MonoidalBiequivalence.ofCoboundary
#print axioms Pointed.Pentagon.classification
#print axioms Pointed.Pentagon.classification_cochains
#print axioms Pointed.Pentagon.gaugeClasses
#print axioms Pointed.Pentagon.Trivialization.inclusionEquiv
#print axioms Pointed.Pentagon.trivialization_iff
#print axioms Pointed.Pentagon.subgroupClasses
#print axioms Pointed.Rep.loops
#print axioms Pointed.Rep.equivalent_iff_morita
#print axioms Pointed.Rep.conjugate_morita_iff
#print axioms Pointed.Rep.embedding
#print axioms Pointed.Rep.locallyEquivalent
#print axioms Pointed.Rep.reconstruction
#print axioms Pointed.Boundary.inside
#print axioms Pointed.Boundary.associative
#print axioms Pointed.Boundary.sector
#print axioms Pointed.Boundary.simple
#print axioms Pointed.Boundary.rank
#print axioms Pointed.Boundary.transport
#print axioms Pointed.Boundary.condensate
#print axioms Pointed.Boundary.lagrangian
#print axioms Pointed.Binary.boundary
#print axioms Pointed.Binary.boundary_iff
#print axioms Pointed.Walls.lifts
#print axioms Pointed.Walls.transport
#print axioms Pointed.Walls.permutationWall
#print axioms Pointed.Walls.permutation_transport
#print axioms Pointed.Examples.diagonal_scalar
#print axioms Pointed.Examples.simple_sectors
#print axioms Pointed.Examples.ranks
#print axioms Pointed.Examples.lagrangians
