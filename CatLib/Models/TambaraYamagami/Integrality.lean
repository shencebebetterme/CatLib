/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:03:08 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.CategoricalDimension

/-!
# The square-order exception in the example after EGNO 9.6.4

The exceptional line has dimension √|A|, whereas the global dimension
is twice the order of A for every parameter pair.
-/

@[expose] public section
namespace CatLib.TambaraYamagami

variable {A k : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]
    [Field k] [IsAlgClosed k] (χ : A → A → kˣ) (τ : k) [IsParameterPair χ τ]

theorem weaklyIntegral : IsWeaklyIntegralFusion (C := Category χ τ) k := by
  refine ⟨2 * (Fintype.card A : ℤ), ?_⟩
  rw [globalFPDim]
  push_cast
  rfl

/-- Testing integrality on the exceptional line suffices. -/
theorem integral_iff_isSquare :
    IsIntegralFusion (C := Category χ τ) k ↔ IsSquare (Fintype.card A) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h (line χ τ .duality)
    rw [line_fpDim, dimension_duality] at hm
    have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
    rw [hm, pow_two] at sq
    exact Int.isSquare_natCast_iff.mp ⟨m, by exact_mod_cast sq.symm⟩
  · rintro ⟨m, hm⟩ V
    have root : Real.sqrt (Fintype.card A) = m := by
      rw [hm, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]
    refine ⟨(∑ a : A, (Module.finrank k (FusionChannels.Fiber V (.grp a)) : ℤ)) +
      Module.finrank k (FusionChannels.Fiber V .duality) * (m : ℤ), ?_⟩
    rw [fpDim_eq_sum, root]
    push_cast
    rfl

/-- Corrected example after 9.6.4, including the group of order two. -/
theorem weaklyIntegral_not_integral_iff :
    (IsWeaklyIntegralFusion (C := Category χ τ) k ∧ ¬ IsIntegralFusion (C := Category χ τ) k) ↔
      ¬ IsSquare (Fintype.card A) := by
  rw [integral_iff_isSquare, and_iff_right (weaklyIntegral χ τ)]

end CatLib.TambaraYamagami
