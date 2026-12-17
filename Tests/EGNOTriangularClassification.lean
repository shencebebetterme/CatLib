/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:55:53 +08:00
-/
import CatLib.TensorCategory.Tannaka.TriangularClassification
import CatLib.HopfAlgebra.Transport

/-! # EGNO Proposition 9.9.28 -/

open CatLib FiniteGroupRepresentations
open scoped TensorProduct MonoidAlgebra
set_option backward.isDefEq.respectTransparency false

universe w

-- The isomorphism respects the antipode as well as the universal R-matrix.
-- No separate finite-dimensionality hypothesis is needed.
example {k : Type w} {H : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Ring H] [HopfAlgebra k H] [IsSemisimpleRing H]
    (q : QuasitriangularStructure k H) (ht : q.IsTriangular) :
    ∃ (G : Type w) (_ : Group G), Finite G ∧
      ∃ (z : G) (hz : ∀ g, g * z = z * g) (sq : z * z = 1) (J : BialgebraTwist k k[G]),
        letI := TwistedBy.hopfAlgebra J.property
        ∃ e : H ≃ₐc[k] TwistedBy J.val,
          (∀ x, HopfAlgebra.antipode k (e x) = e (HopfAlgebra.antipode k x)) ∧
          TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap q.R.val =
            ((parityStructure k z hz sq).twist J.property).R.val := by
  obtain ⟨G, i, fin, z, hz, sq, J, e, he⟩ := q.exists_groupAlgebra_twist ht
  let := TwistedBy.hopfAlgebra J.property
  exact ⟨G, i, fin, z, hz, sq, J, e, antipode_bialgEquiv e, he⟩

#print axioms integral_comul_slide
#print axioms finite_of_normalized_integral
#print axioms finite_of_semisimple
#print axioms BialgebraTwist.recovery
#print axioms BialgebraTwist.pullback
#print axioms BialgebraTwist.pullback_tensor
#print axioms BialgebraTwist.compare_crossing
#print axioms BialgebraTwist.pullback_R
#print axioms QuasitriangularStructure.exists_twist_of_braided
#print axioms ParityR.formula
#print axioms ParityR.structureOfParity
#print axioms ParityR.isTriangular
#print axioms parityStructure
#print axioms parityStructure_triangular
#print axioms parityStructure_action
#print axioms parityBraidedEquivalence
#print axioms FiniteModuleRep.symmetricCategory
#print axioms QuasitriangularStructure.exists_groupAlgebra_twist
#print axioms antipode_bialgEquiv
