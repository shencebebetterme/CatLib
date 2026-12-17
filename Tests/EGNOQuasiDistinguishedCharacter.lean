/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:19:19 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.DistinguishedCharacter

/-! EGNO 6.5.5. The convention uses right multiplication on left integrals. -/

open CategoryTheory CatLib CatLib.FiniteModuleRep

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]

example (ε : H →ₐ[k] k) (h : Module.finrank k (leftIntegrals ε) = 1)
    (I : H) (hI : I ∈ leftIntegrals ε) (x : H) :
    I * x = integralCharacter ε h x • I :=
  mul_eq_integralCharacter_smul ε h I hI x

example (Q : QuasiBialgebra k H) : ofCharacter Q.counit = Q.unit := rfl

variable [IsAlgClosed k] [FiniteDimensional k H] {Q : QuasiBialgebra k H}

example (h : Q.IsQuasiHopf) (I : H) (hI : I ∈ leftIntegrals Q.counit) (x : H) :
    I * x = h.distinguishedCharacter x • I :=
  h.mul_eq_distinguishedCharacter_smul I hI x

example (s : QuasiAntipode Q) (hs : Function.Bijective s.S) (h : Q.IsQuasiHopf) :
    letI := s.finiteTensorCategory hs
    IsDistinguishedObject (ofCharacter h.distinguishedCharacter) :=
  s.isDistinguishedObject_ofCharacter hs

example (s : QuasiAntipode Q) (hs : Function.Bijective s.S) (h : Q.IsQuasiHopf)
    (D : FiniteModuleRep k H) :
    letI := s.finiteTensorCategory hs
    IsDistinguishedObject D → Nonempty (D ≅ ofCharacter h.distinguishedCharacter) :=
  s.iso_of_isDistinguishedObject hs D

#print axioms CatLib.integralCharacter
#print axioms CatLib.mul_eq_integralCharacter_smul
#print axioms CatLib.integralCharacter_eq_iff
#print axioms CatLib.FiniteModuleRep.ofCharacter_iso_iff
#print axioms CatLib.FiniteModuleRep.exists_cyclic_section
#print axioms CatLib.FiniteModuleRep.cover_integralCharacter
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.distinguishedCharacter
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.mul_eq_distinguishedCharacter_smul
#print axioms CatLib.QuasiAntipode.isDistinguishedObject_ofCharacter
#print axioms CatLib.QuasiAntipode.iso_of_isDistinguishedObject
