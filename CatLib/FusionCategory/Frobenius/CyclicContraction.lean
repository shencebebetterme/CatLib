/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:17:06 +08:00
-/
module

public import CatLib.NumberTheory.IntegralPowerSums
public import CatLib.NumberTheory.FinitePlaceNonarchimedean
public import CatLib.FusionCategory.Frobenius.EndpointLoss
import Mathlib.Tactic.Ring

/-!
# Counting meridians and closing a cut edge

The numerical steps of Lemma 5.2 of Hexagon 2612.01644v2. Write `δ = D²`.
Each vertex with two outputs contributes a factor `δ`, and each edge
outside the tree costs one such factor. In the case without a sink,
one denominator remains, independently of the number of cyclic copies.
The realization by a linear map and the link resolutions are inputs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CyclicContraction
open Module NumberField
open scoped NNReal

/-- Vertex counts by number of outputs, and edge counts on and off a
spanning tree. Each output is matched to exactly one input. -/
structure Counts where
  sinks : ℕ
  single : ℕ
  double : ℕ
  tree : ℕ
  off : ℕ
  spanning : tree + 1 = sinks + single + double
  edges : tree + off = single + 2 * double

theorem Counts.balance (c : Counts) : c.off + c.sinks = c.double + 1 := by
  have := c.spanning
  have := c.edges
  omega

variable {k : Type*} [Field k] {δ x : k} {P : k → Prop}

/-- The scalar equation after expanding all meridians. The predicate
on the resolved sum can be local or global integrality. -/
def Resolved (P : k → Prop) (δ : k) (c : Counts) (x : k) : Prop :=
  ∃ z : k, P z ∧ δ ^ c.off * x = δ ^ c.double * z

variable {c : Counts}

theorem Resolved.of_sink (h : Resolved P δ c x) (hd : δ ≠ 0) (ht : 0 < c.sinks) :
    ∃ z, P z ∧ x = δ ^ (c.sinks - 1) * z := by
  obtain ⟨z, hz, eq⟩ := h
  refine ⟨z, hz, mul_left_cancel₀ (pow_ne_zero c.off hd) ?_⟩
  have := c.balance
  rw [← mul_assoc, ← pow_add, show c.off + (c.sinks - 1) = c.double by omega, eq]

theorem Resolved.of_no_sink (h : Resolved P δ c x) (hd : δ ≠ 0) (ht : c.sinks = 0) :
    P (δ * x) := by
  obtain ⟨z, hz, eq⟩ := h
  have := c.balance
  rw [show c.off = c.double + 1 by omega, pow_succ, mul_assoc] at eq
  rw [mul_left_cancel₀ (pow_ne_zero c.double hd) eq]
  exact hz

section Linear
variable [IsAlgClosed k] [CharZero k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (A : End k V)

/-- Multiplying every positive moment by a single nonzero scalar does
not change the conclusion. Weighting by one extra eigenvalue avoids a
condition on the zeroth power. No algebraicity of the matrix is needed. -/
theorem eigenvalue_isIntegral (hd : δ ≠ 0)
    (h : ∀ n : ℕ, 0 < n → IsIntegral ℤ (δ * LinearMap.trace k V (A ^ n)))
    {x : k} (hx : A.HasEigenvalue x) : IsIntegral ℤ x := by
  by_cases hzero : x = 0
  · rw [hzero]
    exact isIntegral_zero
  have fin : {μ | A.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace
  have hm : A.maxGenEigenspace x ≠ ⊥ := hx.le le_top
  refine isIntegral_of_integral_moments fin.toFinset
    (fun μ ↦ δ * (finrank k (A.maxGenEigenspace μ) : k) * μ) ?_
    (fin.mem_toFinset.mpr hm) (mul_ne_zero (mul_ne_zero hd ?_) hzero)
  · intro n
    have e : (∑ μ ∈ fin.toFinset, δ * (finrank k (A.maxGenEigenspace μ) : k) * μ * μ ^ n) =
        δ * LinearMap.trace k V (A ^ (n + 1)) := by
      rw [trace_pow_eq_sum_maxGenEigenspace, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [e]
    exact h _ (Nat.succ_pos _)
  · exact Nat.cast_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hm)

/-- Local form, using only a bound at the chosen nonarchimedean
absolute value. The denominator may itself lie outside the unit ball. -/
theorem cycle_le_one (w : AbsoluteValue k ℝ≥0) (hw : IsNonarchimedean w)
    (hd : δ ≠ 0) (h : ∀ n : ℕ, 0 < n → w (δ * LinearMap.trace k V (A ^ n)) ≤ 1) :
    (∀ x, A.HasEigenvalue x → w x ≤ 1) ∧
      ∀ n : ℕ, w (LinearMap.trace k V (A ^ n)) ≤ 1 := by
  have b : ∃ B : ℝ, ∀ n : ℕ, 0 < n → realAbv w (LinearMap.trace k V (A ^ n)) ≤ B := by
    refine ⟨1 / realAbv w δ, fun n hn ↦ (le_div_iff₀ ((realAbv w).pos hd)).mpr ?_⟩
    rw [mul_comm, ← map_mul]
    exact h n hn
  exact ⟨fun _ hx ↦ eigenvalue_le_one_of_bounded_traces (realAbv w) A b hx,
    trace_pow_le_one_of_bounded_traces (realAbv w) A (realAbv_nonarchimedean hw) b⟩

end Linear

/-- A connected scalar either has a sink, or can be cut to an ordinary
endomorphism whose cyclic copies again admit resolutions without sinks.
The number of vertices is allowed to grow with the number of copies. -/
inductive Connected (P : k → Prop) (δ x : k) : Prop where
  | sink (c : Counts) (ht : 0 < c.sinks) (h : Resolved P δ c x)
  | cut {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (A : End k V) (close : x = LinearMap.trace k V A)
      (copies : ∀ n : ℕ, 0 < n → ∃ c : Counts, c.sinks = 0 ∧
        Resolved P δ c (LinearMap.trace k V (A ^ n)))

variable [IsAlgClosed k] [CharZero k]

theorem Connected.isIntegral (h : Connected (IsIntegral ℤ) δ x)
    (hd : δ ≠ 0) (hi : IsIntegral ℤ δ) : IsIntegral ℤ x := by
  cases h with
  | sink c ht e =>
    obtain ⟨z, hz, rfl⟩ := e.of_sink hd ht
    exact (hi.pow _).mul hz
  | cut A close copies =>
    have hs : ∀ y, A.HasEigenvalue y → IsIntegral ℤ y := by
      intro y hy
      refine eigenvalue_isIntegral A hd ?_ hy
      intro n hn
      obtain ⟨c, ht, e⟩ := copies n hn
      exact e.of_no_sink hd ht
    rw [close]
    simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues A hs 1

theorem Connected.le_one (w : AbsoluteValue k ℝ≥0) (hw : IsNonarchimedean w)
    (h : Connected (fun z ↦ w z ≤ 1) δ x) (hd : δ ≠ 0) (hi : w δ ≤ 1) : w x ≤ 1 := by
  cases h with
  | sink c ht e =>
    obtain ⟨z, hz, rfl⟩ := e.of_sink hd ht
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right bot_le hz).trans (pow_le_one₀ bot_le hi)
  | cut A close copies =>
    have hs := cycle_le_one A w hw hd (by
      intro n hn
      obtain ⟨c, ht, e⟩ := copies n hn
      exact e.of_no_sink hd ht)
    rw [close]
    simpa only [pow_one] using hs.2 1

variable {ι : Type*} [Fintype ι]

/-- Disjoint unions, including the empty graph. -/
theorem product_isIntegral (hd : δ ≠ 0) (hi : IsIntegral ℤ δ)
    (f : ι → k) (h : ∀ i, Connected (IsIntegral ℤ) δ (f i)) :
    IsIntegral ℤ (∏ i, f i) :=
  IsIntegral.prod _ fun i _ ↦ (h i).isIntegral hd hi

theorem product_le_one_of_finitePlace {K : IntermediateField ℚ ℂ} [NumberField K]
    (v : FinitePlace K) (w : AbsoluteValue ℂ ℝ≥0) (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a)
    {D : ℂ} (hd : D ≠ 0) (hi : w D ≤ 1) (f : ι → ℂ)
    (h : ∀ i, Connected (fun z ↦ w z ≤ 1) (D ^ 2) (f i)) : w (∏ i, f i) ≤ 1 := by
  rw [map_prod]
  refine Finset.prod_le_one ?_
  intro i _
  apply (h i).le_one w (nonarchimedean_of_finitePlace v w hw) (pow_ne_zero _ hd)
  rw [map_pow]
  exact pow_le_one₀ bot_le hi

end CatLib.Frobenius.CyclicContraction
