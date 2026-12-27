/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Cyclic expansions of families of root values
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicExpansion
open scoped LaurentPolynomial

/-- The profile need only be continuous and compactly supported. -/
def IsExpansionProfile (f : ℝ → ℝ) : Prop := Continuous f ∧ HasCompactSupport f

/-- The term `(1/p) ∑_α ∑_(n ∈ ℤ) a ^ (2βn + α) f_α (n/p)` of a cyclic expansion. -/
def cyclicTerm (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (p : ℕ) (a : ℂˣ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
    ((a ^ (2 * (β : ℤ) * n + (α : ℕ)) : ℂˣ) : ℂ) * (f α (n / p) : ℂ)

/-- The sequence `t` has a cyclic expansion with Laurent polynomial `P`. A term `t p` stands for an
element of the cyclotomic field of the primitive `2p`-th roots of unity tensored with `ℝ`, given
by its value `t p a` at each such root `a`. For large even `p` it is `P(A)` plus a profile term
plus an error `∑_(n ≤ p) c_n A ^ n` with all `|c_n| ≤ C / p`. -/
def IsCyclicExpansion (t : ℕ → ℂˣ → ℂ) (P : ℤ[T;T⁻¹]) : Prop :=
  ∃ (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ), (∀ α, IsExpansionProfile (f α)) ∧
    ∃ (C : ℝ) (p₀ : ℕ), ∀ p ≥ p₀, Even p → ∃ c : Fin (p + 1) → ℝ, (∀ n, |c n| ≤ C / p) ∧
      ∀ a : ℂˣ, IsPrimitiveRoot a (2 * p) →
        t p a = LaurentPolynomial.eval₂ (Int.castRingHom ℂ) a P + cyclicTerm β f p a +
          ∑ n : Fin (p + 1), (c n : ℂ) * (a : ℂ) ^ (n : ℕ)

theorem bracketEval_eq_sum (a : ℂˣ) (P : ℤ[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) a P = ∑ l ∈ P.coeff.support, (P.coeff l : ℂ) * ((a ^ l : ℂˣ) : ℂ) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LaurentPolynomial.single_eq_C_mul_T]
  simp

/-- A profile is bounded and vanishes outside a bounded interval. -/
theorem exists_bound {f : ℝ → ℝ} (hf : IsExpansionProfile f) :
    ∃ M R : ℕ, (∀ x, |f x| ≤ M) ∧ ∀ x, (R : ℝ) < |x| → f x = 0 := by
  obtain ⟨hc, hs⟩ := hf
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨M', hM'⟩ := exists_nat_ge M
  obtain ⟨R', hR'⟩ := exists_nat_ge R
  refine ⟨M', R', fun x => le_trans (hM x) hM', fun x hx => image_eq_zero_of_notMem_tsupport
    fun hmem => ?_⟩
  have := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  linarith

end CatLib.CyclicExpansion
