/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:29 +08:00
-/
import CatLib.OperatorAlgebra.Subfactor.VonNeumann
import CatLib.OperatorAlgebra.VonNeumann.IndexBelowFour

open CatLib.Subfactor VonNeumannAlgebra

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
    (h : N ≤ M) (hN : N.IsFactor) (hM : M.IsFactor) (ht : M.IsTrace τ)
    (hsmall : jonesIndex N M < 4) :
    ∃ B : Basis (Inclusion.ofFactors h hN hM ht), ENNReal.ofReal B.index = jonesIndex N M := by
  obtain ⟨B⟩ := (finiteIndex_iff_nonempty_basis h hN hM ht).mp (ne_top_of_lt hsmall)
  exact ⟨B, (B.jonesIndex_eq_index h hN hM ht).symm⟩

#print axioms CatLib.Subfactor.jonesIndex_mul
#print axioms CatLib.Subfactor.jonesIndex_eq_one_iff
#print axioms VonNeumannAlgebra.jonesIndex_eq_four_mul_cos_sq_of_lt_four
