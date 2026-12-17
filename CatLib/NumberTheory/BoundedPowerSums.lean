/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:30:59 +08:00
-/
module

public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.Ring

/-! # Bounded power sums and traces

The last step of Lemma 5.2 of Hexagon 2612.01644v2 concerns the ordinary
linear trace on the space obtained by cutting an edge. To isolate one term
of the power sum, successive differences `S(n+1) - μ * S(n)` eliminate the
other eigenvalues one at a time. This is Vandermonde elimination without a
choice of ordering. Generalized eigenspaces account for multiplicities.
-/

public section
namespace CatLib.Frobenius
open Module

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)

/-- Algebraic integers lie in the closed unit ball of a nonarchimedean absolute value. -/
theorem abv_le_one_of_isIntegral (hv : IsNonarchimedean v) {x : K}
    (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let w : Valuation K NNReal := {
    toFun := fun a ↦ ⟨v a, v.nonneg _⟩
    map_zero' := NNReal.eq (map_zero v)
    map_one' := NNReal.eq (map_one v)
    map_mul' := fun a b ↦ NNReal.eq (map_mul v a b)
    map_add_le_max' := hv }
  exact (Valuation.integer.integers w).isIntegral_iff_v_le_one.mp
    (hx.tower_top (A := w.integer))

/-- A finite sum stays in the nonarchimedean closed unit ball. -/
theorem abv_sum_le_one (hv : IsNonarchimedean v) {ι : Type*} {s : Finset ι}
    {f : ι → K} (hf : ∀ i ∈ s, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

/-- Given bounded moments `∑ μ ∈ s, c μ * μ ^ n`, every `λ ∈ s` with
`c λ ≠ 0` satisfies `v λ ≤ 1`. The bound need only hold for positive powers. -/
theorem le_one_of_bounded_power_sums (s : Finset K) (c : K → K)
    (h : ∃ C : ℝ, ∀ n : ℕ, 0 < n → v (∑ μ ∈ s, c μ * μ ^ n) ≤ C)
    {x : K} (hx : x ∈ s) (hc : c x ≠ 0) : v x ≤ 1 := by
  classical
  induction s using Finset.eraseInduction generalizing c with
  | H s ih =>
    obtain ⟨C, hC⟩ := h
    by_cases hother : ∃ y ∈ s, y ≠ x
    · obtain ⟨y, hy, hne⟩ := hother
      refine ih y hy (fun μ ↦ c μ * (μ - y)) ⟨C + v y * C, ?_⟩
        (Finset.mem_erase.mpr ⟨hne.symm, hx⟩) (mul_ne_zero hc (sub_ne_zero.mpr hne.symm))
      intro n hn
      have elim : (∑ μ ∈ s.erase y, c μ * (μ - y) * μ ^ n) =
          (∑ μ ∈ s, c μ * μ ^ (n + 1)) - y * ∑ μ ∈ s, c μ * μ ^ n := by
        rw [Finset.sum_erase_eq_sub hy, sub_self, mul_zero, zero_mul, sub_zero,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun μ _ ↦ by ring
      rw [elim]
      refine (v.sub_le_add _ _).trans (add_le_add (hC _ (Nat.succ_pos _)) ?_)
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left (hC n hn) (v.nonneg _)
    · by_contra! hlarge
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / v (c x)) hlarge
      have hh := hC (n + 1) (Nat.succ_pos _)
      rw [Finset.sum_eq_single_of_mem x hx (fun y hy hne ↦
        (hother ⟨y, hy, hne⟩).elim), map_mul, map_pow, mul_comm] at hh
      exact hn.not_ge ((pow_le_pow_right₀ hlarge.le (Nat.le_succ n)).trans
        ((le_div_iff₀ (v.pos hc)).mpr hh))

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On a generalized eigenspace the nilpotent part contributes zero to every
power trace, giving `tr(T^n) = dim(V) * x^n`. -/
theorem trace_pow_of_nilpotent_sub_scalar (T : End K V) (x : K)
    (ht : IsNilpotent (T - algebraMap K (End K V) x)) (n : ℕ) :
    LinearMap.trace K V (T ^ n) = (finrank K V : K) * x ^ n := by
  induction n with
  | zero => simp [LinearMap.trace_one]
  | succ n ih =>
    rw [pow_succ, End.mul_eq_comp, LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent x
      ((Commute.refl T).pow_left n) ht, ih]
    ring

variable [IsAlgClosed K] (A : End K V)

/-- The trace of `A^n` is the sum of the eigenvalue powers, weighted by
dimensions of the full generalized eigenspaces. -/
theorem trace_pow_eq_sum_maxGenEigenspace (n : ℕ) :
    let hfin : {μ | A.maxGenEigenspace μ ≠ ⊥}.Finite :=
      WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace
    LinearMap.trace K V (A ^ n) =
      ∑ μ ∈ hfin.toFinset, (finrank K (A.maxGenEigenspace μ) : K) * μ ^ n := by
  classical
  intro hfin
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    A.independent_maxGenEigenspace A.iSup_maxGenEigenspace_eq_top
  have hA := A.mapsTo_maxGenEigenspace_of_comm (Commute.refl A)
  have hpow := A.mapsTo_maxGenEigenspace_of_comm ((Commute.refl A).pow_right n)
  rw [LinearMap.trace_eq_sum_trace_restrict' hds hfin hpow]
  apply Finset.sum_congr rfl
  intro μ _
  rw [← End.pow_restrict n (hA μ) (hpow μ)]
  exact trace_pow_of_nilpotent_sub_scalar _ μ
    (A.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ) n

/-- Integral eigenvalues imply integral traces of all nonnegative powers. -/
theorem trace_pow_isIntegral_of_integral_eigenvalues
    (h : ∀ x, A.HasEigenvalue x → IsIntegral ℤ x) (n : ℕ) :
    IsIntegral ℤ (LinearMap.trace K V (A ^ n)) := by
  rw [trace_pow_eq_sum_maxGenEigenspace]
  apply IsIntegral.sum
  intro μ hμ
  have hfin : {μ | A.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace
  have hm : A.HasUnifEigenvalue μ ⊤ := hfin.mem_toFinset.mp hμ
  exact (isIntegral_natCast _).mul ((h μ (hm.lt zero_lt_one)).pow n)

variable [CharZero K]

/-- Bounded traces of positive powers force each eigenvalue into the closed
unit ball. Characteristic zero ensures that the multiplicity is nonzero. -/
theorem eigenvalue_le_one_of_bounded_traces
    (h : ∃ C : ℝ, ∀ n : ℕ, 0 < n → v (LinearMap.trace K V (A ^ n)) ≤ C)
    {x : K} (hx : A.HasEigenvalue x) : v x ≤ 1 := by
  have hfin : {μ | A.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace
  have hm : A.maxGenEigenspace x ≠ ⊥ := hx.le le_top
  apply le_one_of_bounded_power_sums v hfin.toFinset
    (fun μ ↦ (finrank K (A.maxGenEigenspace μ) : K)) _ (hfin.mem_toFinset.mpr hm)
  · exact Nat.cast_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hm)
  · simpa only [trace_pow_eq_sum_maxGenEigenspace A] using h

/-- At a nonarchimedean place any uniform bound on the positive power
traces improves to a bound of one. No diagonalizability is required. -/
theorem trace_pow_le_one_of_bounded_traces (hv : IsNonarchimedean v)
    (h : ∃ C : ℝ, ∀ n : ℕ, 0 < n → v (LinearMap.trace K V (A ^ n)) ≤ C) (n : ℕ) :
    v (LinearMap.trace K V (A ^ n)) ≤ 1 := by
  rw [trace_pow_eq_sum_maxGenEigenspace]
  apply abv_sum_le_one v hv
  intro μ hμ
  have hfin : {μ | A.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace
  have hm : A.HasUnifEigenvalue μ ⊤ := hfin.mem_toFinset.mp hμ
  have hle := eigenvalue_le_one_of_bounded_traces v A h (hm.lt zero_lt_one)
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) hle)).trans
    (hv.apply_natCast_le_one (by simp) (map_one v))

end CatLib.Frobenius
