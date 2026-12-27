/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.VonNeumann.IndexMultiplicative
public import CatLib.OperatorAlgebra.VonNeumann.IndexRestriction

@[expose] public section
/-! # Jones' theorem on the values below four -/

open scoped ENNReal NNReal

namespace VonNeumannAlgebra

universe u

/-- **Jones' index theorem** (restriction below `4`).

Route: Jones' proof (Index for subfactors, Theorem 4.3.1) iterates the basic construction
(`CatLib.AlgebraicTower.Datum.next`), takes the Jones projections `e_1, e_2, …` with
`e_i e_{i±1} e_i = τ e_i`, `τ = [M : N]⁻¹`, and the Markov trace (`CatLib.AlgebraicTower.exists_tower`),
and shows that positivity of the trace on the Wenzl projections forces `τ ≤ 1/4` or
`τ⁻¹ = 4 cos² (π / n)` (`CatLib.JonesRestriction.jones_restriction_of_lt` with
`CatLib.JonesRestriction.exists_jonesP_neg`). Departures: the index is the Hattori–Stallings rank of `M` as
a left `N`-module rather than a coupling constant, so a bridge is needed
(`VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top`): a finite dual basis of `M` over `N`
yields a finite Pimsner–Popa basis of the trace-preserving conditional expectation onto `N`, proved
in the standard representation of `M` on the completion for its trace. Its sum `∑ b i * star (b i)`
is central, hence a scalar (`CatLib.Subfactor.IsQuasiBasis.exists_sum_eq_smul_one`), which is the index by
uniqueness of the trace of the factor `N` (`CatLib.Subfactor.jonesIndex_eq_of_isQuasiBasis_of_isFactor`).
The tower is built algebraically from the basis, not as von Neumann algebras on `L²` spaces, and the
restriction on the scalar is `CatLib.Subfactor.restriction_of_pimsnerPopaBasis` (Jones' recursion for the
traces of the Wenzl projections). -/
theorem jonesIndex_eq_four_mul_cos_sq_of_lt_four {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : jonesIndex N M < 4) :
    ∃ n : ℕ, 3 ≤ n ∧ jonesIndex N M = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2) := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  have hH : Nontrivial H := CatLib.Subfactor.nontrivial_of_isTrace hτ
  have hE := hτ.isExpectation_traceExpectation hNM
  have hτE : ∀ x ∈ M, τ (traceExpectation N τ x) = τ x :=
    fun x hx => hτ.traceExpectation_trace hNM hx
  obtain ⟨n, b, hb⟩ :=
    exists_isQuasiBasis_of_jonesIndex_ne_top hM.1 hNM hτ (ne_top_of_lt h)
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM.1 hE
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hidx := CatLib.Subfactor.jonesIndex_eq_of_isQuasiBasis_of_isFactor hN.1 hE hτ hτE hb hr'
  rcases CatLib.Subfactor.restriction_of_pimsnerPopaBasis hτ hE hτE hb hr' with h4 | ⟨m, hm, hc⟩
  · exfalso
    rw [hidx] at h
    have h4' : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      exact ENNReal.ofReal_le_ofReal h4
    exact absurd h (not_lt.mpr h4')
  · exact ⟨m, hm, by rw [hidx, hc]⟩

end VonNeumannAlgebra
