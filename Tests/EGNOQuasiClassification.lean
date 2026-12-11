import CatLib.TensorCategory.Reconstruction.Quasi.Classification

/-! EGNO 5.12.7. Both maps are the assignments of (5.26) on representatives. -/

open CatLib

universe w
variable (k : Type w) [Field k]

example (P : QuasiFiberPair k) :
    (QuasiFiberPair.classification k).symm ⟦P.endQuasiBialgebra⟧ = ⟦P⟧ :=
  (QuasiFiberPair.classification k).symm_apply_apply ⟦P⟧

example (A : FiniteQuasiBialgebra k) :
    QuasiFiberPair.classification k ⟦A.representations⟧ = ⟦A⟧ :=
  (QuasiFiberPair.classification k).apply_symm_apply ⟦A⟧

#print axioms QuasiFiberStructure.precomp_isNormalized
#print axioms FiberEnd.TensorCompatible.associator
#print axioms FiberEnd.TensorCompatible.comul
#print axioms FiberEnd.TensorCompatible.associator_val
#print axioms FiberEnd.pullbackGaugeEquiv
#print axioms FiberEnd.gaugeEquiv_of_quasiFiberEquivalent
#print axioms QuasiFiberPair.representations_endQuasiBialgebra
#print axioms FiniteQuasiBialgebra.endQuasiBialgebra_representations
#print axioms QuasiFiberPair.classification
