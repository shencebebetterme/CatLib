/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:22:03 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Schur

/-! # Convex combinations of normalized characters

If `αᵢ βᵢ / dᵢ = ∑ⱼ wⱼ χⱼ(i)` with `wⱼ ≥ 0`, the triple sum against
`γ` is its formal codegree times the weight of all rows equal to `γ`.
Repeated rows are allowed, as happens when restricting characters.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped Classical ComplexOrder
variable {I A J : Type*} [Fintype I] [Ring A] [Fintype J]
  (B : BasedRingData I A) (hu : B.IsUnital)
  (α β : A →+* ℂ) (χ : J → A →+* ℂ) (w : J → ℝ)
  (prod : ∀ i, α (B.basis i) * β (B.basis i) / (B.fpDim (B.basis i) : ℂ) =
    ∑ j, (w j : ℂ) * χ j (B.basis i))

include hu prod

/-- Orthogonality reads off the coefficient of each spectral projection. -/
theorem schurSum_eq_weight (γ : A →+* ℂ) :
    B.schurSum α β γ = ∑ j, (w j : ℂ) * if χ j = γ then (B.rowMass γ : ℂ) else 0 := by
  have step (i : I) : star (α (B.basis i)) * star (β (B.basis i)) * γ (B.basis i) /
      (B.fpDim (B.basis i) : ℂ) = ∑ j, (w j : ℂ) * (star (χ j (B.basis i)) * γ (B.basis i)) := by
    have eq := congrArg (starRingEnd ℂ) (prod i)
    simp only [map_div₀,map_mul,map_sum,Complex.conj_ofReal,← Complex.star_def] at eq
    rw [mul_div_right_comm,eq,Finset.sum_mul]
    simp only [mul_assoc]
  unfold schurSum
  simp_rw [step]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  have h := B.evaluate_characterVector hu (χ j) γ
  rw [B.complexCharacter_sum] at h
  simp_rw [B.characterVector_coeff] at h
  rw [h]
  split_ifs with eq
  · rw [eq]
  · rfl

theorem schurSum_nonneg_of_expansion (nonneg : ∀ j, 0 ≤ w j) (γ : A →+* ℂ) :
    0 ≤ B.schurSum α β γ := by
  rw [B.schurSum_eq_weight hu α β χ w prod γ]
  refine Finset.sum_nonneg fun j _ => _root_.mul_nonneg (Complex.zero_le_real.mpr (nonneg j)) ?_
  split
  · exact Complex.zero_le_real.mpr (B.rowMass_pos hu _).le
  · exact le_rfl

end CatLib.BasedRingData
