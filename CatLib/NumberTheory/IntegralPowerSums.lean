/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:37:01 +08:00
-/
module

public import CatLib.NumberTheory.BoundedPowerSums
public import CatLib.NumberTheory.PowerBounded
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.Ring

/-! # Integral power traces detect integral eigenvalues

Vandermonde elimination puts all powers in a finite span over the ring
containing the moments. We first use the algebraic numbers to establish
algebraicity, then the algebraic integers to obtain a common denominator.
-/

public section
namespace CatLib.Frobenius
open Module
variable {K : Type*} [Field K]

private theorem finite_span_of_moments (R : Type*) [CommRing R] [Algebra R K]
    (s : Finset K) (c : K → K) (M : Submodule R K) (hM : M.FG)
    (h : ∀ n : ℕ, (∑ μ ∈ s, c μ * μ ^ n) ∈ M)
    {x : K} (hx : x ∈ s) (hc : c x ≠ 0) :
    ∃ N : Submodule R K, N.FG ∧ ∀ n : ℕ, x ^ n ∈ N := by
  classical
  induction s using Finset.eraseInduction generalizing c M with
  | H s ih =>
    by_cases hother : ∃ y ∈ s, y ≠ x
    · obtain ⟨y, hy, hne⟩ := hother
      refine ih y hy (fun μ ↦ c μ * (μ - y)) (M ⊔ M.map (LinearMap.mul R K y))
        (hM.sup (hM.map _)) ?_ (Finset.mem_erase.mpr ⟨hne.symm, hx⟩)
        (mul_ne_zero hc (sub_ne_zero.mpr hne.symm))
      intro n
      have elim : (∑ μ ∈ s.erase y, c μ * (μ - y) * μ ^ n) =
          (∑ μ ∈ s, c μ * μ ^ (n + 1)) - y * ∑ μ ∈ s, c μ * μ ^ n := by
        rw [Finset.sum_erase_eq_sub hy, sub_self, mul_zero, zero_mul, sub_zero,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun μ _ ↦ by ring
      rw [elim]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (h _))
        (Submodule.mem_sup_right ⟨_, h n, rfl⟩)
    · refine ⟨M.map (LinearMap.mul R K (c x)⁻¹), hM.map _, fun n ↦ ⟨_, h n, ?_⟩⟩
      rw [Finset.sum_eq_single_of_mem x hx (fun y hy hne ↦
        (hother ⟨y, hy, hne⟩).elim)]
      exact inv_mul_cancel_left₀ hc _

private theorem finite_span_of_integral_sums {R : Type*} [CommRing R] [Algebra R K]
    (S : Subalgebra R K)
    (s : Finset K) (c : K → K)
    (h : ∀ n : ℕ, IsIntegral ℤ (∑ μ ∈ s, c μ * μ ^ n))
    (hs : ∀ x : K, IsIntegral ℤ x → x ∈ S)
    {x : K} (hx : x ∈ s) (hc : c x ≠ 0) :
    ∃ N : Submodule S K, N.FG ∧ ∀ n : ℕ, x ^ n ∈ N := by
  apply finite_span_of_moments S s c _ (Submodule.fg_span_singleton 1) _ hx hc
  intro n
  exact Submodule.mem_span_singleton.mpr ⟨⟨_, hs _ (h n)⟩, mul_one _⟩

variable [CharZero K]

/-- Integral moments force each point of nonzero weight to be algebraic. -/
theorem isAlgebraic_of_integral_moments (s : Finset K) (c : K → K)
    (h : ∀ n : ℕ, IsIntegral ℤ (∑ μ ∈ s, c μ * μ ^ n))
    {x : K} (hx : x ∈ s) (hc : c x ≠ 0) : IsAlgebraic ℚ x := by
  let L := algebraicClosure ℚ K
  obtain ⟨M, hM, hp⟩ := finite_span_of_integral_sums L.toSubalgebra s c h
    (fun _ ha ↦ mem_algebraicClosure_iff'.mpr ha.tower_top) hx hc
  have hl : IsIntegral L x := by
    apply IsIntegral.of_mem_of_fg (Algebra.adjoin L {x}) _ x
      (Algebra.self_mem_adjoin_singleton L x)
    have : Module.Finite L M := Module.Finite.iff_fg.mpr hM
    apply Module.Finite.iff_fg.mp
    apply Submodule.finiteDimensional_of_le (S₂ := M)
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact hp n
  exact (isIntegral_trans (R := ℚ) x hl).isAlgebraic

/-- A fixed denominator for all powers can be extracted even if the original
finite expansion involved transcendental vectors. Project them onto the
algebraic numbers before clearing their denominators. -/
theorem isIntegral_of_integral_moments (s : Finset K) (c : K → K)
    (h : ∀ n : ℕ, IsIntegral ℤ (∑ μ ∈ s, c μ * μ ^ n))
    {x : K} (hx : x ∈ s) (hc : c x ≠ 0) : IsIntegral ℤ x := by
  classical
  let L := algebraicClosure ℚ K
  have hxL : x ∈ L := mem_algebraicClosure_iff.mpr (isAlgebraic_of_integral_moments s c h hx hc)
  obtain ⟨M, ⟨b, rfl⟩, hp⟩ := finite_span_of_integral_sums (integralClosure ℤ K) s c h
    (fun _ h ↦ h) hx hc
  let i := Algebra.linearMap L K
  obtain ⟨π, hπ⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective i from (algebraMap L K).injective))
  have : Algebra.IsAlgebraic ℤ L := ⟨fun z ↦
    (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (Algebra.IsAlgebraic.isAlgebraic z)⟩
  obtain ⟨m, hm, int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (b.image π)
  have halg (z : K) (hz : z ∈ Submodule.span (integralClosure ℤ K) (b : Set K)) :
      IsIntegral ℤ ((m : K) * i (π z)) := by
    induction hz using Submodule.span_induction with
    | mem y hy =>
      have hc := (isIntegral_algebraMap_iff (B := K)).mpr
        (int (π y) (Finset.mem_image_of_mem π hy))
      rw [zsmul_eq_mul, map_mul, map_intCast] at hc
      exact hc
    | zero => rw [map_zero, map_zero, mul_zero]; exact isIntegral_zero
    | add a b _ _ ha hb => rw [map_add, map_add, mul_add]; exact ha.add hb
    | smul a z _ ih =>
      let a' : L := ⟨a, mem_algebraicClosure_iff'.mpr (a.property.tower_top (A := ℚ))⟩
      change IsIntegral ℤ ((m : K) * i (π (a' • z)))
      rw [map_smul, map_smul, Algebra.smul_def, mul_left_comm]
      exact (show IsIntegral ℤ (a : K) from a.property).mul ih
  apply isIntegral_of_integral_natCast_mul_pow x m.natAbs (Int.natAbs_pos.mpr hm)
  intro n _
  have he : i (π (x ^ n)) = x ^ n := congrArg i (LinearMap.congr_fun hπ (⟨x, hxL⟩ ^ n))
  have hi := halg _ (hp n)
  rw [he] at hi
  rcases Int.eq_nat_or_neg m with ⟨a, rfl | rfl⟩
  · simpa using hi
  · simpa using hi.neg

/-- Integral ordinary traces of positive powers imply integral spectrum
in characteristic zero. No field of definition is required. -/
theorem isIntegral_eigenvalue_of_integral_traces [IsAlgClosed K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (A : End K V)
    (h : ∀ n : ℕ, 0 < n → IsIntegral ℤ (LinearMap.trace K V (A ^ n)))
    {x : K} (hx : A.HasEigenvalue x) : IsIntegral ℤ x := by
  have hfin : {μ | A.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace
  have hm : A.maxGenEigenspace x ≠ ⊥ := hx.le le_top
  apply isIntegral_of_integral_moments hfin.toFinset
    (fun μ ↦ (finrank K (A.maxGenEigenspace μ) : K)) _ (hfin.mem_toFinset.mpr hm)
  · exact Nat.cast_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hm)
  · intro n
    rw [← trace_pow_eq_sum_maxGenEigenspace A]
    cases n with
    | zero => rw [pow_zero, LinearMap.trace_one]; exact isIntegral_natCast _
    | succ n => exact h _ (Nat.succ_pos _)

end CatLib.Frobenius
