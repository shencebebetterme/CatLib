/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:37:53 +08:00
-/
import CatLib.TensorCategory.Reconstruction.HopfClassification

open CategoryTheory CatLib
universe w
variable (k : Type w) [Field k]

example (H : FiniteHopfAlgebra k) : HasBijectiveAntipode k H.A := H.antipode_bijective

example (H : FiniteHopfAlgebra k) :
    IsTensorCategory k H.representations.C := inferInstance

example (P : TensorFiberPair k) :
    TensorFiberPair.classification k ⟦P⟧ = ⟦P.endHopfAlgebra⟧ := rfl

example (H : FiniteHopfAlgebra k) :
    (TensorFiberPair.classification k).symm ⟦H⟧ = ⟦H.representations⟧ := rfl

example (P Q : TensorFiberPair k) :
    TensorFiberPair.classification k ⟦P⟧ = TensorFiberPair.classification k ⟦Q⟧ ↔
      FiberEquivalent k P.F Q.F :=
  (TensorFiberPair.classification k).injective.eq_iff.trans Quotient.eq

example (H K : FiniteHopfAlgebra k) :
    (TensorFiberPair.classification k).symm ⟦H⟧ =
      (TensorFiberPair.classification k).symm ⟦K⟧ ↔ Nonempty (H.A ≃ₐc[k] K.A) :=
  (TensorFiberPair.classification k).symm.injective.eq_iff.trans Quotient.eq

#print axioms TensorFiberPair.tensorCategory
#print axioms TensorFiberPair.antipode_bijective
#print axioms TensorFiberPair.endHopfAlgebra
#print axioms FiniteHopfAlgebra.representations
#print axioms TensorFiberPair.classification
