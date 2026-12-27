/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:59:14 +08:00
-/
module

public import CatLib.NumberTheory.CyclicExpansion.Kernel
public import CatLib.NumberTheory.CyclicExpansion.CoefficientBound

/-! # Obstructions to periodicity from nonunit Laurent coefficients
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicExpansion
open scoped LaurentPolynomial
open Module Filter

variable {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]}

/-- A nonzero nonunit polynomial forces a loss of nearly twice the
normalizing dimension in the rank of a fixed product of binomials. -/
theorem exists_rank_gap (h : IsCyclicExpansion t P) (h₀ : P ≠ 0) (h₁ : ¬IsUnit P)
    {b : ℝ} (hb : b < 2) (B : ℝ) (k : ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ r : ℕ in atTop, ∀ A : ℂˣ, IsPrimitiveRoot A (4*r) →
      ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (U : Module.End ℂ V) (D : ℝ), 0 < D → (finrank ℂ V : ℝ) ≤ B * D →
        IsScaledTrace t k r A U D → IsOfFinOrder U →
        (finrank ℂ (LinearMap.range (Polynomial.aeval U (supportPolynomial P A k N))) : ℝ)
          + b * D ≤ finrank ℂ V := by
  obtain ⟨N,hN,r₀,he⟩ := exists_finrank_ker_aeval h (sub_pos.mpr hb) B k
  refine ⟨N,hN,eventually_atTop.mpr ⟨r₀,?_⟩⟩
  intro r hr A ha V _ _ _ U D hD hB ht hU
  have hm := he r hr A ha U D hD hB hU ht
  refine le_trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    (by linarith [two_le_sum_abs_coeff h₀ h₁]) hD.le).trans hm)) ?_
  exact_mod_cast (Polynomial.aeval U (supportPolynomial P A k N)).finrank_range_add_finrank_ker.le

/-- A normalization making the space smaller than twice the reference
dimension excludes finite order independently of any rank estimate. -/
theorem eventually_infinite_of_dimension (h : IsCyclicExpansion t P)
    (h₀ : P ≠ 0) (h₁ : ¬IsUnit P) {B : ℝ} (hB : B < 2) (k : ℤ) :
    ∀ᶠ r : ℕ in atTop, ∀ A : ℂˣ, IsPrimitiveRoot A (4*r) →
      ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (U : Module.End ℂ V) (D : ℝ), 0 < D → (finrank ℂ V : ℝ) ≤ B * D →
        IsScaledTrace t k r A U D → ¬IsOfFinOrder U := by
  obtain ⟨b,hb,hb'⟩ := exists_between hB
  obtain ⟨N,_,hn⟩ := exists_rank_gap h h₀ h₁ hb' B k
  filter_upwards [hn] with r hr
  intro A ha V _ _ _ U D hD hd ht hU
  have he := hr A ha U D hD hd ht hU
  exact (mul_lt_mul_of_pos_right hb hD).not_ge
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (he.trans hd))

end CatLib.CyclicExpansion
