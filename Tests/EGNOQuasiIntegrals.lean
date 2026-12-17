/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:16:42 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.Integrals

open CatLib

variable {k H : Type*} [Field k] [IsAlgClosed k] [Ring H] [Algebra k H]
    [Module.Finite k H] {Q : QuasiBialgebra k H} (h : Q.IsQuasiHopf)

include h in
example : Module.finrank k (leftIntegrals Q.counit) = 1 ∧
    Module.finrank k (rightIntegrals Q.counit) = 1 :=
  ⟨h.finrank_leftIntegrals, h.finrank_rightIntegrals⟩

#print axioms CatLib.finrank_leftIntegrals_of_frobenius
#print axioms CatLib.QuasiAntipode.integralEquiv
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.finrank_leftIntegrals
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.finrank_rightIntegrals
