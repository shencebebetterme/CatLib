/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:21:01 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.Maschke

open CategoryTheory CatLib

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    {Q : QuasiBialgebra k H} (h : Q.IsQuasiHopf)
    {t : H} (ht : t ∈ leftIntegrals Q.counit) (nz : t ≠ 0)

include h ht in
example (a : Q.counit t ≠ 0) : ∀ X : FiniteModuleRep k H, IsFiniteSemisimple X :=
  h.semisimple_rep_of_counit_ne_zero ht a

variable [FiniteDimensional k H]
include h

example : IsSemisimpleRing H ↔ ∀ X : FiniteModuleRep k H, IsFiniteSemisimple X :=
  h.semisimple_iff_rep

include ht nz
example : IsSemisimpleRing H ↔ Q.counit t ≠ 0 :=
  h.semisimple_iff_counit_ne_zero ht nz

example : List.TFAE [IsSemisimpleRing H, Q.counit t ≠ 0, t ^ 2 ≠ 0,
    ∃ a : k, a ≠ 0 ∧ IsIdempotentElem (a • t)] :=
  h.semisimple_tfae ht nz

#print axioms CatLib.FiniteModuleRep.isSemisimpleRing_of_semisimple
#print axioms CatLib.counit_ne_zero_of_isSemisimpleRing
#print axioms CatLib.exists_normalized_leftIntegral_of_isSemisimpleRing
#print axioms CatLib.QuasiBialgebra.projective_unit_of_normalized_integral
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.semisimple_rep_of_counit_ne_zero
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.semisimple_iff_counit_ne_zero
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.semisimple_iff_rep
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.semisimple_tfae
