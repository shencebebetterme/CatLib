/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:04:35 +08:00
-/
import CatLib.OperatorAlgebra.VonNeumann.Kosaki.Jones
import CatLib.OperatorAlgebra.VonNeumann.Kosaki.Multiplicative
import CatLib.OperatorAlgebra.Subfactor.VonNeumann

open CatLib.Subfactor VonNeumannAlgebra

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
    (h : N ≤ M) (hN : N.IsFactor) (hM : M.IsFactor) (ht : M.IsTrace τ) :
    kosakiIndex N M (traceExpectation N τ) ≠ ⊤ ↔
      Nonempty (Basis (Inclusion.ofFactors h hN hM ht)) := by
  rw [kosakiIndex_eq_jonesIndex hN hM ht (ht.isExpectation_traceExpectation h)
    (fun _ hx => ht.traceExpectation_trace h hx)]
  exact finiteIndex_iff_nonempty_basis h hN hM ht

#print axioms CatLib.Subfactor.kosakiIndex_eq_jonesIndex
#print axioms CatLib.Subfactor.kosakiIndex_comp
#print axioms CatLib.Subfactor.kosakiIndex_eq_one_iff
