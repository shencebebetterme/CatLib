/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.VonNeumann.Kosaki.Value
public import CatLib.OperatorAlgebra.VonNeumann.IndexMultiplicative
public import CatLib.OperatorAlgebra.VonNeumann.TraceExpectationNormal
public import CatLib.OperatorAlgebra.VonNeumann.DirectedSup

@[expose] public section
/-
The index of Kosaki of the expectation that preserves the trace is the index of Jones.
-/

/-!
# The indices of Kosaki and Jones

## Main results

* `CatLib.Subfactor.kosakiIndex_eq_jonesIndex`: the index of Kosaki of the conditional expectation that
  preserves the trace is the index of Jones.
-/

open VonNeumannAlgebra

namespace CatLib.Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {τ : (H →L[ℂ] H) → ℂ}

/-- **Kosaki's index extends the Jones index**: for a factor `M` with a trace `τ`, a subfactor `N`
and the conditional expectation `E` of `M` onto `N` that preserves `τ` it is `[M : N]`. -/
theorem kosakiIndex_eq_jonesIndex (hN : N.IsFactor) (hM : M.IsFactor) (hτ : M.IsTrace τ)
    (hE : CatLib.Subfactor.IsExpectation N M E) (hτE : ∀ x ∈ M, τ (E x) = τ x) :
    kosakiIndex N M E = jonesIndex N M := by
  have := CatLib.Subfactor.nontrivial_of_isTrace hτ
  have h {x} (hx : x ∈ M) : E x = traceExpectation N τ x := hτ.eq_traceExpectation hE hτE hx
  have hf : CatLib.Subfactor.IsFaithfulOn M E := fun x hx h0 =>
    hτ.isFaithfulOn_traceExpectation hE.1 x hx (h (mul_mem (star_mem hx) hx) ▸ h0)
  have hn : CatLib.Subfactor.IsNormalOn M E := fun s hs h0 hd x hx => by
    have hxM : x ∈ M := M.mem_of_isLUB hs h0 hd hx
    rw [h hxM, Set.image_congr fun y hy => h (hs hy)]
    exact hτ.isNormalOn_traceExpectation hE.1 s hs h0 hd x hx
  rw [kosakiIndex_eq_factorBasisIndex hN hM hE hn hf, CatLib.Subfactor.factorBasisIndex_eq_quasiBasisIndex hN hM hE]
  rw [jonesIndex_eq_quasiBasisIndex_traceExpectation hN hM hE.le hτ]
  exact quasiBasisIndex_congr fun _ hx => h hx

end CatLib.Subfactor
