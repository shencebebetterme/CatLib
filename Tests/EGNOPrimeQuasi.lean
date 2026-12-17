/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:43:47 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.PrimeCyclic

open CatLib Module
open scoped Classical

variable {k H : Type} [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [Algebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H] {Q : QuasiBialgebra k H}

example (h : Q.IsQuasiHopf) (hp : (finrank k H).Prime) :
    ∃ R : QuasiBialgebra k (MonoidAlgebra k (Multiplicative (ZMod (finrank k H)))),
      R.IsQuasiHopf ∧ Nonempty (R.GaugeEquiv Q) := by
  obtain ⟨R, _, _, hr, _, _, e, _⟩ := h.cyclic_of_prime hp
  exact ⟨R, hr, e⟩

#print axioms QuasiBialgebra.IsQuasiHopf.fusion_rank
#print axioms QuasiBialgebra.IsQuasiHopf.fusion_dimension
#print axioms QuasiBialgebra.IsQuasiHopf.commute_of_prime
#print axioms QuasiAntipode.ordinaryHopf
#print axioms QuasiBialgebra.Character.scalar_pentagon
#print axioms QuasiBialgebra.Character.scalar_unit
#print axioms QuasiBialgebra.Character.ext₃
#print axioms QuasiBialgebra.Character.withAssociator
#print axioms QuasiBialgebra.Character.transport
#print axioms QuasiBialgebra.IsQuasiHopf.cyclic_of_prime
