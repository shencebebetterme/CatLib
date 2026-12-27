/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:05:59 +08:00
-/
module

public import CatLib.NumberTheory.CyclicExpansion.MassBound
public import CatLib.LinearAlgebra.BandedFamily.Limit

/-! # Periodicity tests for words of finite-range operators
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicExpansion
open scoped LaurentPolynomial
open BandedFamily Module Filter
universe u

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]}

/-- Exponents used after correcting for the scalar in the trace formula. -/
def shiftedSupport (P : ℤ[T;T⁻¹]) (k : ℤ) : List ℤ :=
  P.coeff.support.toList.map (· - k)

theorem supportPolynomial_eq (P : ℤ[T;T⁻¹]) (A : ℂˣ) (k : ℤ) (N : ℕ) :
    supportPolynomial P A k N = ((shiftedSupport P k).map fun z : ℤ =>
      Polynomial.X ^ N - Polynomial.C ((A : ℂ) ^ (z * N))).prod := by
  simp [supportPolynomial,shiftedSupport,List.map_map,Function.comp_def,Finset.prod_map_toList]

/-- Obtaining the rank density from a second representation, possibly at
a singular parameter. The second representation need not be faithful. -/
theorem rank_density_of_limit {W : Type*} [AddCommGroup W] [Module ℂ W]
    (w : List (BandedFamily ι κ × Module.End ℂ W)) (a : ℂˣ) (e : (ι → ℤ) → κ → W)
    (P : ℤ[T;T⁻¹]) (k : ℤ) (N : ℕ) {d : ℝ}
    (hc : ∀ ε > 0, ∀ L₀ : ℕ, ∃ (σ₀ : ι → ℤ) (L : ℕ), L₀ ≤ L ∧
      (∀ p ∈ w, ∀ σ ∈ cube σ₀ L, ∀ τ : ι → ℤ,
        (∀ i, |τ i - σ i| ≤ (((shiftedSupport P k).length + 1) * (N + 1) *
          wordRadius (w.map Prod.fst) : ℕ)) → p.1.ActsInLimit a e p.2 τ) ∧
      (d - ε) * (L : ℝ) ^ Fintype.card ι ≤
        finrank ℂ (Submodule.span ℂ (Set.range fun v : cube σ₀ L × κ =>
          Polynomial.aeval (w.map Prod.snd).prod (supportPolynomial P a k N) (e v.1 v.2)))) :
    (binomialFamily (wordFamily (w.map Prod.fst)) N (shiftedSupport P k)).HasRankDensity d := by
  intro ε hε L₀
  obtain ⟨σ₀,L,hL,hlim,hspan⟩ := hc ε hε L₀
  obtain ⟨hden,hr⟩ := finrank_span_le_rank_block a.ne_zero w N (shiftedSupport P k) σ₀ L hlim
  rw [supportPolynomial_eq] at hspan
  exact ⟨σ₀,L,hL,hden,hspan.trans (by exact_mod_cast hr)⟩

/-- Checking the local action only on the original operator suffices.
The margin needed by the product is absorbed into the interior width. -/
theorem eventually_infinite_of_banded (h : IsCyclicExpansion t P)
    (h₀ : P ≠ 0) (h₁ : ¬ IsUnit P) {n c : ℝ} (hn : 1 < n) (hc : 0 < c)
    (k : ℤ) (B : ℕ) (T : BandedFamily ι κ) (m : ℕ)
    (hT : ∀ N > 0, (T.binomialFamily N (shiftedSupport P k)).HasRankDensity (n-1)) :
    ∃ ε > 0, ∃ M, ∀ᶠ r : ℕ in atTop, ∀ A : ℂˣ, IsPrimitiveRoot A (4*r) →
      ∀ {W : Type u} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (U : Module.End ℂ W) (D : ℝ) (e : (ι → ℤ) → κ → W) (R : Finset (ι → ℤ)),
        IsScaledTrace t k r A U D → IsLatticeLevel e R r B M D n c ε →
        (∀ σ ∈ boxInterior R m, T.ActsAt e U A σ) → ¬ IsOfFinOrder U := by
  let es := shiftedSupport P k
  let reach (N : ℕ) := (es.length + 1) * (N * T.radius)
  obtain ⟨ε,hε,N,_,M,he⟩ := eventually_infinite_of_rank_density.{u} h (sub_pos.mpr hn) hc
    (n := n) (by linarith [two_le_sum_abs_coeff h₀ h₁]) k B
    (fun N => T.binomialFamily N es) (fun N => m + reach N) hT
  refine ⟨ε,hε,M,?_⟩
  filter_upwards [he] with r hr
  intro A ha W _ _ _ U D e R ht hl hact
  apply hr A ha U D e R ht hl
  intro σ hσ
  rw [supportPolynomial_eq]
  apply ActsAt.binomialFamily A.ne_zero N es
  intro τ hτ
  apply hact
  intro υ hυ
  apply hσ
  intro i
  rw [Nat.cast_add]
  exact (abs_sub_le _ (τ i) _).trans (add_le_add (hυ i) (by simpa [reach] using hτ i))

end CatLib.CyclicExpansion
