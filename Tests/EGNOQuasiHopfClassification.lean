/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:53:50 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.HopfClassification

/-! EGNO 5.13.7. The relation on tensor categories requires no specified fiber isomorphism. -/

open CategoryTheory CatLib
universe w
variable {k : Type w} [Field k]

example (P R : QuasiFiberTensorCategory k) :
    P ≈ R ↔ ∃ e : P.C ≌ R.C, e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  Iff.rfl

example (P : QuasiFiberTensorCategory k) : IsTensorCategory k P.C := inferInstance

example (A : FiniteQuasiHopfAlgebra k) :
    A.representations.endQuasiHopfAlgebra ≈ A :=
  Quotient.exact ((QuasiFiberTensorCategory.classification k).apply_symm_apply ⟦A⟧)

example (P : QuasiFiberTensorCategory k) :
    P.endQuasiHopfAlgebra.representations ≈ P :=
  Quotient.exact ((QuasiFiberTensorCategory.classification k).symm_apply_apply ⟦P⟧)

#print axioms CatLib.QuasiFiberTensorCategory.ofQuasiFiber
#print axioms CatLib.QuasiFiberTensorCategory.equivalent_iff
#print axioms CatLib.FiniteQuasiHopfAlgebra.representations
#print axioms CatLib.QuasiFiberTensorCategory.endQuasiHopfAlgebra
#print axioms CatLib.QuasiFiberTensorCategory.endQuasiHopfAlgebra_congr
#print axioms CatLib.QuasiFiberTensorCategory.classification
#print axioms CatLib.QuasiFiberTensorCategory.classification_mk
#print axioms CatLib.QuasiFiberTensorCategory.classification_symm_mk

example (A B : FiniteQuasiHopfAlgebra k) (h : A.representations ≈ B.representations) :
    Nonempty (A.Q.GaugeEquiv B.Q) :=
  (FiniteQuasiHopfAlgebra.equivalent_iff A B).mpr h

#print axioms QuasiBialgebra.gauge_iff_tensorEquivalent
#print axioms FiniteQuasiHopfAlgebra.class_eq_iff
