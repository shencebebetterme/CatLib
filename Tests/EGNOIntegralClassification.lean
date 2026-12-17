/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:04:36 +08:00
-/
import CatLib.TensorCategory.IntegralFiber.Classification

/-! EGNO 6.1.14–15. Both inverse laws use plain linear monoidal equivalence. -/

open CategoryTheory CatLib

universe w
variable (k : Type w) [Field k] [IsAlgClosed k]

example (P : IntegralTensorCategory k) :
    IntegralTensorCategory.classification k ⟦P.withFiber.endQuasiHopfAlgebra⟧ = ⟦P⟧ :=
  (IntegralTensorCategory.classification k).apply_symm_apply ⟦P⟧

example (A : FiniteQuasiHopfAlgebra k) :
    (IntegralTensorCategory.classification k).symm
      ⟦IntegralTensorCategory.ofFiber A.representations⟧ = ⟦A⟧ :=
  (IntegralTensorCategory.classification k).symm_apply_apply ⟦A⟧

#print axioms SimpleProjectiveCovers.isIntegral_of_representation
#print axioms SimpleProjectiveCovers.isIntegral_iff_quasiHopf
#print axioms IntegralTensorCategory.withFiber
#print axioms IntegralTensorCategory.ofFiber
#print axioms IntegralTensorCategory.equivalent_iff
#print axioms IntegralTensorCategory.forgetFiber
#print axioms IntegralTensorCategory.classification
