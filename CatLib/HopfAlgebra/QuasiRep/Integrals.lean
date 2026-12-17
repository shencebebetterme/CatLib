/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:16:04 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Frobenius
public import CatLib.HopfAlgebra.QuasiRep.IntegralLine

/-! # Left and right integrals for quasi-Hopf algebras (EGNO 6.5.3) -/

@[expose] public section
namespace CatLib.QuasiBialgebra.IsQuasiHopf

variable {k H : Type*} [Field k] [IsAlgClosed k] [Ring H] [Algebra k H]
    [Module.Finite k H] {Q : QuasiBialgebra k H} (h : Q.IsQuasiHopf)
include h

/-- The left integrals form a line, spanned by the Frobenius preimage of ε. -/
theorem finrank_leftIntegrals : Module.finrank k (leftIntegrals Q.counit) = 1 := by
  obtain ⟨e, he⟩ := h.exists_frobeniusEquiv
  exact finrank_leftIntegrals_of_frobenius Q.counit e he

/-- Transport the left integral line for the pulled-back augmentation through S. -/
theorem finrank_rightIntegrals : Module.finrank k (rightIntegrals Q.counit) = 1 := by
  obtain ⟨e, he⟩ := h.exists_frobeniusEquiv
  obtain ⟨s, hs⟩ := h
  rw [← (s.integralEquiv Q.counit hs).finrank_eq]
  exact finrank_leftIntegrals_of_frobenius _ e he

end CatLib.QuasiBialgebra.IsQuasiHopf
