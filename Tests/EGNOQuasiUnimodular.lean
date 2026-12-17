/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:23:55 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.Unimodular

open CatLib

variable {k H : Type*} [Field k] [IsAlgClosed k] [Ring H] [Algebra k H]
    [Module.Finite k H] {Q : QuasiBialgebra k H}

example (s : QuasiAntipode Q) (hs : Function.Bijective s.S) :
    letI := s.finiteTensorCategory hs
    IsUnimodularCategory (FiniteModuleRep k H) ↔
      leftIntegrals Q.counit = rightIntegrals Q.counit :=
  s.isUnimodularCategory_iff hs

example [IsSemisimpleRing H] (h : Q.IsQuasiHopf) :
    h.distinguishedCharacter = Q.counit ∧
      leftIntegrals Q.counit = rightIntegrals Q.counit :=
  ⟨h.distinguishedCharacter_eq_counit, h.hasCoincidentIntegrals⟩

#print axioms CatLib.hasCoincidentIntegrals_iff
#print axioms CatLib.QuasiAntipode.isUnimodularCategory_iff
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.distinguishedCharacter_eq_counit
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.hasCoincidentIntegrals
