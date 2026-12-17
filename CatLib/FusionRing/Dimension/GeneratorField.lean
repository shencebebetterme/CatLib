/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:16:38 +08:00
-/
module

public import CatLib.FusionRing.Grading.PowerSupport
public import CatLib.FusionRing.Dimension.DimensionFields
public import CatLib.FusionRing.Analysis.Spectrum

/-! # Dimension fields of generators

Gannon and Schopieray, arXiv:1912.12260, Propositions 1.5–1.7.
The support criterion applies to positive elements. The conclusion
about the field of a generator applies to the entire Grothendieck ring.
-/

@[expose] public section
noncomputable section
open IntermediateField
namespace CatLib
variable {I A : Type*} [Ring A] [Fintype I]

namespace PositiveBasis
variable (B : PositiveBasis I A)

theorem fpDim_mem_of_support (K : IntermediateField ℚ ℂ) (x : A)
    (h : ∀ i, B.basis.repr x i ≠ 0 → (B.fpDim (B.basis i) : ℂ) ∈ K) :
    (B.fpDim x : ℂ) ∈ K := by
  rw [← B.basis.sum_repr x, map_sum, Complex.ofReal_sum]
  apply K.sum_mem
  intro i _
  by_cases e : B.basis.repr x i = 0
  · simp [e]
  rw [map_smul, zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast]
  exact K.mul_mem (K.intCast_mem _) (h i e)

theorem fpDim_mem_simpleFPField (x : A) : (B.fpDim x : ℂ) ∈ B.simpleFPField :=
  B.fpDim_mem_of_support _ x fun i _ => B.mem_simpleFPField i

end PositiveBasis

namespace BasedRingData
variable (B : BasedRingData I A) (hu : B.IsUnital)
include hu

/-- Every conjugate of a virtual dimension is real. -/
theorem fpDim_totallyReal (σ : ℂ ≃ₐ[ℚ] ℂ) (x : A) :
    star (σ (B.fpDim x : ℂ)) = σ (B.fpDim x : ℂ) := by
  let f := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  let χ := σ.toRingHom.comp (Complex.ofRealHom.comp f)
  have real (i) : star (χ (B.basis i)) = χ (B.basis i) := by
    rw [← B.character_star hu χ i]
    exact congrArg (fun d : ℝ => σ (d : ℂ)) (B.fpDim_dual i)
  change star (χ x) = χ x
  rw [← B.basis.sum_repr x]
  simp only [map_sum, map_zsmul, star_sum, star_zsmul, real]

theorem fpDim_mem_iff_support (K : IntermediateField ℚ ℂ) {x : A}
    (hx : ∀ i, 0 ≤ B.basis.repr x i) :
    (B.fpDim x : ℂ) ∈ K ↔
      ∀ i, B.basis.repr x i ≠ 0 → (B.fpDim (B.basis i) : ℂ) ∈ K :=
  ⟨fun h _ => B.fpDim_mem_of_occurs hu (B.isTransitive_of_unital hu) K hx h,
    B.fpDim_mem_of_support K x⟩

/-- Basis elements with dimension in K are closed under duality and fusion. -/
theorem fpDim_closed (K : IntermediateField ℚ ℂ) {i j : I}
    (hi : (B.fpDim (B.basis i) : ℂ) ∈ K) (hj : (B.fpDim (B.basis j) : ℂ) ∈ K) :
    (B.fpDim (B.basis (B.dual i)) : ℂ) ∈ K ∧
      ∀ l, B.coeff i j l ≠ 0 → (B.fpDim (B.basis l) : ℂ) ∈ K := by
  refine ⟨by rwa [B.fpDim_dual], (B.fpDim_mem_iff_support hu K
    (x := B.basis i * B.basis j) (B.mul_nonneg i j)).mp ?_⟩
  let f := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  change (f _ : ℂ) ∈ K
  rw [map_mul, Complex.ofReal_mul]
  exact K.mul_mem hi hj

theorem simpleFPField_eq_of_powerGenerates {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i)
    (gen : B.PowerGenerates x) : B.simpleFPField = ℚ⟮(B.fpDim x : ℂ)⟯ := by
  refine le_antisymm (adjoin_le_iff.mpr ?_)
    (adjoin_simple_le_iff.mpr (B.fpDim_mem_simpleFPField x))
  rintro _ ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := gen i
  refine (B.fpDim_mem_iff_support hu _ (B.pow_coords_nonneg hx n)).mp ?_ i hn
  let f := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  change (f (x ^ n) : ℂ) ∈ _
  rw [map_pow, Complex.ofReal_pow]
  exact IntermediateField.pow_mem _ (mem_adjoin_simple_self ℚ _) n

end BasedRingData
end CatLib
