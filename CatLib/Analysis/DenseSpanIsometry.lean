/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Subspace

/-! # Unitary equivalence of families with dense span -/

@[expose] public section

open scoped InnerProductSpace

open Submodule in
/-- Two families of vectors with dense spans and the same inner products are carried to each
other by a unitary. -/
theorem LinearIsometryEquiv.exists_of_inner_eq {J E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {v : J → E} {w : J → F}
    (hv : (span ℂ (Set.range v)).topologicalClosure = ⊤)
    (hw : (span ℂ (Set.range w)).topologicalClosure = ⊤)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) : ∃ U : E ≃ₗᵢ[ℂ] F, ∀ j, U (v j) = w j := by
  have hdv : DenseRange (Finsupp.linearCombination ℂ v) := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact dense_iff_topologicalClosure_eq_top.2 hv
  have hdw : DenseRange (Finsupp.linearCombination ℂ w) := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact dense_iff_topologicalClosure_eq_top.2 hw
  have hn : ∀ l, ‖Finsupp.linearCombination ℂ w l‖ = ‖Finsupp.linearCombination ℂ v l‖ := by
    intro l
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    simp_rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, h]
  refine ⟨(LinearEquiv.refl ℂ (J →₀ ℂ)).extendOfIsometry (Finsupp.linearCombination ℂ v)
    (Finsupp.linearCombination ℂ w) hdv hdw hn, fun j => ?_⟩
  simpa using LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ (J →₀ ℂ))
    (Finsupp.linearCombination ℂ v) (Finsupp.linearCombination ℂ w) hdv hdw hn
    (Finsupp.single j 1)
