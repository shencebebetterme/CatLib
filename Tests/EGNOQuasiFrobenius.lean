/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:15:10 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.Frobenius

open CatLib

universe u v
variable {k : Type u} {H : Type v} [Field k] [IsAlgClosed k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] {Q : QuasiBialgebra k H} (h : Q.IsQuasiHopf)

include h

example : ∃ e : H ≃ₗ[k] Module.Dual k H, ∀ a b c : H, e (a * b) c = e b (c * a) :=
  h.exists_frobeniusEquiv

example :
    letI := coregularModule k H
    Nonempty (H ≃ₗ[H] Module.Dual k H) :=
  h.frobenius

#print axioms CatLib.QuasiFiberStructure.finrank_of_invertible
#print axioms CatLib.QuasiFiberStructure.finrank_dual
#print axioms CatLib.SimpleProjectiveCovers.integralRegularObject_selfDual
#print axioms CatLib.QuasiAntipode.exists_frobeniusEquiv_of_selfDual
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.exists_frobeniusEquiv
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.frobenius
