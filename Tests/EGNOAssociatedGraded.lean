/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:06:01 +08:00
-/
import CatLib.HopfAlgebra.AssociatedGraded.Bosonization

/-! EGNO 8.25.5. The input here is the original pointed Hopf algebra,
with no given grading or bialgebra projection. -/

open CatLib CatLib.IsPointedCoalgebra CatLib.SplitGrading CatLib.RadfordBiproduct
open Coalgebra MonoidAlgebra

noncomputable section

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (pt : IsPointedCoalgebra k A)

example : HopfAlgebra k pt.associatedGraded := inferInstance

example : IsPointedCoalgebra k pt.associatedGraded := pt.associatedGraded_pointed

example : GroupLike k A ≃* GroupLike k pt.associatedGraded := pt.associatedGradedGroup

example (g h : GroupLike k A) :
    (pt.associatedGradedGroup g * pt.associatedGradedGroup h).val =
      (show pt.associatedGraded from (g*h).val) := by
  rw [← map_mul, associatedGradedGroup_val]

example :
    let i := liftGroupLikeBialgHom (R := k) (A := pt.associatedGraded)
    Bosonization (k := k) (A := pt.associatedGraded)
      (K := MonoidAlgebra k (GroupLike k pt.associatedGraded)) i
      pt.associatedGradedProjection pt.associatedGradedProjection_split
      ≃ₐc[k] pt.associatedGraded := pt.associatedGradedBosonization

#print axioms exists_of_filtration
#print axioms quotientEquiv
#print axioms gr_symbol
#print axioms gr_comp
#print axioms tensorPart_internal
#print axioms gr_map
#print axioms gradedRing
#print axioms gradedCoalgebra
#print axioms gradedBialgebra
#print axioms gradedHopfAlgebra
#print axioms Coradical.bidegree_eq_zero
#print axioms Coradical.comul_bidegree
#print axioms Coradical.filteredCoalgebra
#print axioms Coradical.mul_stage
#print axioms Coradical.antipode_stage
#print axioms Coradical.filteredAlgebra
#print axioms Coradical.filteredAntipode
#print axioms coradical_le
#print axioms graded_coradical_le
#print axioms gradeZero
#print axioms graded_pointed
#print axioms groupLikeMulEquiv
#print axioms coradicalGrading_stage
#print axioms associatedGradedLayer
#print axioms associatedGraded_pointed
#print axioms associatedGraded_coradical
#print axioms associatedGradedGroup
#print axioms associatedGraded_counit
#print axioms associatedGraded_comul
#print axioms associatedGradedProjection
#print axioms associatedGradedProjection_split
#print axioms associatedGradedBosonization
#print axioms bosonizationEquiv_pure
#print axioms associatedGradedBraidedHopf
