/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:50:06 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.FiniteAntipode

open CatLib

#check QuasiAntipode.exists_iso_dual
#check QuasiAntipode.action_eq_of_antipode_eq
#check QuasiAntipode.injective
#check QuasiAntipode.bijective
#check QuasiAntipode.isQuasiHopf

#print axioms QuasiAntipode.exists_iso_dual
#print axioms QuasiAntipode.action_eq_of_antipode_eq
#print axioms QuasiAntipode.injective
#print axioms QuasiAntipode.bijective
#print axioms QuasiAntipode.isQuasiHopf

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
    {Q : QuasiBialgebra k H} (s : QuasiAntipode Q)

example : Function.Bijective s.S := s.bijective
example (h : Nonempty (QuasiAntipode Q)) : Q.IsQuasiHopf := h.elim fun t => t.isQuasiHopf
