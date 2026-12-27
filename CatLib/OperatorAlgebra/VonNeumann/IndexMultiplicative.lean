/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.VonNeumann.IndexBridge
public import CatLib.OperatorAlgebra.VonNeumann.BridgeTransfer

@[expose] public section
/-!
# Reduction of the Jones index to the index of the trace-preserving expectation

For factors `N ≤ M` with a trace `τ` of `M`, the Jones index of `N` in `M` is the index of the
trace-preserving conditional expectation `VonNeumannAlgebra.traceExpectation N τ`.
Finite generation produces a finite Pimsner–Popa basis. The index is `1` exactly when
`N = M` and is multiplicative along `N ≤ M ≤ P`.
-/

open scoped ENNReal NNReal

namespace CatLib.Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {N M P : VonNeumannAlgebra H} {E E' : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {τ : (H →L[ℂ] H) → ℂ}

/-- The index of a map on `M` depends only on the values of the map on `M`. -/
theorem quasiBasisIndex_congr (h : ∀ x ∈ M, E x = E' x) :
    quasiBasisIndex M E = quasiBasisIndex M E' := by
  unfold quasiBasisIndex
  refine iInf_congr fun r => iInf_congr_Prop ⟨?_, ?_⟩ fun _ => rfl
  · rintro ⟨n, b, hb, hs⟩
    exact ⟨n, b, hb.congr h, hs⟩
  · rintro ⟨n, b, hb, hs⟩
    exact ⟨n, b, hb.congr fun x hx => (h x hx).symm, hs⟩

/-- A Hilbert space carrying a von Neumann algebra with a trace is nonzero. -/
theorem nontrivial_of_isTrace (hτ : M.IsTrace τ) : Nontrivial H := by
  by_contra hH
  rw [not_nontrivial_iff_subsingleton] at hH
  have h1 : (1 : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
  have h2 := hτ.map_one
  rw [h1, hτ.map_zero] at h2
  exact zero_ne_one h2

/-- In a factor `M`, the sum `∑ i, b i * star (b i)` of a Pimsner–Popa basis for a conditional
expectation is a nonnegative real multiple of the identity. -/
theorem IsQuasiBasis.exists_sum_eq_smul_one [Nontrivial H] (hM : M.IsFactor)
    (hE : IsExpectation N M E) {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsQuasiBasis M E b) :
    ∃ r : ℝ≥0, ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H) := by
  have hZ : ∑ i, b i * star (b i) ∈ M :=
    sum_mem fun i _ => mul_mem (hb.mem i) (star_mem (hb.mem i))
  obtain ⟨c, hc⟩ := hM _ hZ
    (VonNeumannAlgebra.mem_commutant_iff.mpr fun x hx => hb.sum_mul_star_comm hE hx)
  have hc0 : 0 ≤ c • (1 : H →L[ℂ] H) := by
    rw [← hc]
    exact Finset.sum_nonneg fun i _ => mul_star_self_nonneg _
  obtain ⟨r, rfl⟩ := exists_nnreal_of_smul_one_nonneg hc0
  exact ⟨r, hc⟩

/-- A conditional expectation onto a subalgebra of a factor `M` that has a finite Pimsner–Popa
basis has finite index. -/
theorem IsQuasiBasis.quasiBasisIndex_ne_top [Nontrivial H] (hM : M.IsFactor)
    (hE : IsExpectation N M E) {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsQuasiBasis M E b) : quasiBasisIndex M E ≠ ⊤ := by
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM hE
  rw [quasiBasisIndex_eq hE hb hr]
  exact ENNReal.coe_ne_top

/-- The Jones index of factors `N ≤ M` with a trace `τ` of `M` is the index of the
trace-preserving conditional expectation. -/
theorem jonesIndex_eq_quasiBasisIndex_traceExpectation (hN : N.IsFactor) (hM : M.IsFactor)
    (hNM : N ≤ M) (hτ : M.IsTrace τ) :
    VonNeumannAlgebra.jonesIndex N M =
      quasiBasisIndex M (VonNeumannAlgebra.traceExpectation N τ) := by
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  have hE := hτ.isExpectation_traceExpectation hNM
  have hτE : ∀ x ∈ M, τ (VonNeumannAlgebra.traceExpectation N τ x) = τ x :=
    fun x hx => hτ.traceExpectation_trace hNM hx
  by_cases h : quasiBasisIndex M (VonNeumannAlgebra.traceExpectation N τ) = ⊤
  · rw [h]
    by_contra hne
    obtain ⟨n, b, hb⟩ := VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ hne
    exact hb.quasiBasisIndex_ne_top hM hE h
  · exact jonesIndex_eq_quasiBasisIndex hN hE hτ hτE h

/-- The Jones index of factors `N ≤ M` with a trace on `M` is `1` exactly when
`N = M`. -/
theorem jonesIndex_eq_one_iff (hN : N.IsFactor) (hM : M.IsFactor) (hNM : N ≤ M)
    (hτ : M.IsTrace τ) : VonNeumannAlgebra.jonesIndex N M = 1 ↔ N = M := by
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  rw [jonesIndex_eq_quasiBasisIndex_traceExpectation hN hM hNM hτ]
  exact quasiBasisIndex_eq_one_iff (hτ.isExpectation_traceExpectation hNM)

/-- The Jones index is multiplicative along factors `N ≤ M ≤ P` with a trace on `P`. -/
theorem jonesIndex_mul (hN : N.IsFactor) (hM : M.IsFactor) (hP : P.IsFactor)
    (hNM : N ≤ M) (hMP : M ≤ P) (hτ : P.IsTrace τ) :
    VonNeumannAlgebra.jonesIndex N P =
      VonNeumannAlgebra.jonesIndex M P * VonNeumannAlgebra.jonesIndex N M := by
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  have hτM : M.IsTrace τ := hτ.of_le hMP
  have hE := hτM.isExpectation_traceExpectation hNM
  have hF := hτ.isExpectation_traceExpectation hMP
  rw [jonesIndex_eq_quasiBasisIndex_traceExpectation hN hP (hNM.trans hMP) hτ,
    jonesIndex_eq_quasiBasisIndex_traceExpectation hM hP hMP hτ,
    jonesIndex_eq_quasiBasisIndex_traceExpectation hN hM hNM hτM,
    ← quasiBasisIndex_comp hE hF fun z hz hc =>
      hM z hz (VonNeumannAlgebra.mem_commutant_iff.mpr hc)]
  exact quasiBasisIndex_congr fun x hx => (hτ.traceExpectation_traceExpectation hNM hMP hx).symm

end CatLib.Subfactor
