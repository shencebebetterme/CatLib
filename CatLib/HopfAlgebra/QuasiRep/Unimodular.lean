/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:22:29 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.CoincidentIntegrals
public import CatLib.HopfAlgebra.QuasiRep.DistinguishedCharacter
public import CatLib.HopfAlgebra.QuasiRep.Maschke

/-! # Unimodularity of quasi-Hopf algebras (EGNO 6.5.7 and 6.5.9) -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory FiniteModuleRep

variable {k H : Type*} [Field k] [IsAlgClosed k] [Ring H] [Algebra k H]
    [Module.Finite k H] {Q : QuasiBialgebra k H}

namespace QuasiBialgebra.IsQuasiHopf
variable (h : Q.IsQuasiHopf)

/-- Equality of integral spaces is the triviality of the distinguished character. -/
theorem hasCoincidentIntegrals_iff_character :
    HasCoincidentIntegrals Q.counit ↔ h.distinguishedCharacter = Q.counit :=
  hasCoincidentIntegrals_iff Q.counit h.finrank_leftIntegrals h.finrank_rightIntegrals

/-- A normalized integral in a semisimple algebra detects the character via ε. -/
theorem distinguishedCharacter_eq_counit [IsSemisimpleRing H] :
    h.distinguishedCharacter = Q.counit := by
  obtain ⟨t, ht, hn⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing Q.counit
  exact integralCharacter_eq_of_counit_ne_zero Q.counit h.finrank_leftIntegrals ht
    (hn ▸ one_ne_zero)

include h in
/-- In a semisimple quasi-Hopf algebra every left integral is a right integral
and conversely. -/
theorem hasCoincidentIntegrals [IsSemisimpleRing H] : HasCoincidentIntegrals Q.counit :=
  h.hasCoincidentIntegrals_iff_character.mpr h.distinguishedCharacter_eq_counit

end QuasiBialgebra.IsQuasiHopf

namespace QuasiAntipode

set_option backward.isDefEq.respectTransparency false

/-- The categorical and algebraic definitions of unimodularity agree. -/
theorem isUnimodularCategory_iff (s : QuasiAntipode Q) (hs : Function.Bijective s.S) :
    letI := s.finiteTensorCategory hs
    IsUnimodularCategory (FiniteModuleRep k H) ↔ HasCoincidentIntegrals Q.counit := by
  let := s.finiteTensorCategory hs
  have h : Q.IsQuasiHopf := ⟨s, hs⟩
  rw [h.hasCoincidentIntegrals_iff_character]
  constructor
  · intro hu
    exact (ofCharacter_iso_iff _ _).mp
      ((s.isDistinguishedObject_ofCharacter hs).nonempty_iso k hu)
  · intro hα
    have hd : IsDistinguishedObject (ofCharacter h.distinguishedCharacter) :=
      s.isDistinguishedObject_ofCharacter hs
    rw [hα] at hd
    exact hd

end QuasiAntipode
end CatLib
