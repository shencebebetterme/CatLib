/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:11:26 +08:00
-/
module

public import CatLib.OperatorAlgebra.VonNeumann.JonesTowerNextFactor

@[expose] public section

/-! # Algebraic bases from Jones towers -/

namespace CatLib.Subfactor.IsPimsnerPopaBasis

open VonNeumannAlgebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → H →L[ℂ] H}
  {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M τ E b)

/-- A right basis in a Jones tower gives a left basis for the algebraic
inclusion. Uniqueness identifies the expectation with the canonical one. -/
noncomputable def toBasis :
    Basis (Inclusion.ofFactors hb.le hb.isIIOneFactor_left.1 hb.isIIOneFactor_right.1 hb.isTrace) :=
  Basis.ofQuasiBasis _ _ _ _ ((hb.isQuasiBasis.reindex (Fintype.equivFin ι).symm).congr
    fun _ hx => hb.isTrace.eq_traceExpectation hb.isConditionalExpectation.isExpectation
      hb.isConditionalExpectation.preserves hx)

/-- The algebraic basis extracted from the tower computes the Jones index. -/
theorem jonesIndex_eq_index : jonesIndex N M = ENNReal.ofReal hb.toBasis.index :=
  hb.toBasis.jonesIndex_eq_index hb.le hb.isIIOneFactor_left.1 hb.isIIOneFactor_right.1 hb.isTrace

end CatLib.Subfactor.IsPimsnerPopaBasis
