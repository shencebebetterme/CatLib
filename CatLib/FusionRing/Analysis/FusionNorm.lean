/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:51:12 +08:00
-/
module

public import CatLib.FusionRing.Analysis.PerronWeights
public import CatLib.LinearAlgebra.PerronFrobenius
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Operator norms of a fusion basis

Proposition 2.6 of Liu, Palcoux and Wu. For a nonnormal regular
matrix, use the positive eigenvector on its adjoint times itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionAlgebraBasis
open scoped Classical Matrix.Norms.L2Operator
open Finset Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A]
  [StarModule ℂ A] (B : FusionAlgebraBasis I A)

/-- Operator norm for left multiplication in the orthonormal basis. -/
def dimension (i : I) : ℝ := ‖(B.left i).map Complex.ofReal‖

theorem dimension_eq (i : I) : B.dimension i = B.fpWeights.value i := by
  have : Nonempty I := ⟨B.unit⟩
  let M := B.left i
  let d := B.fpWeights.value
  have e (j : I) : B.left j *ᵥ d = d j • d :=
    B.fpWeights.multiplicative_iff.mp B.fpWeights_multiplicative j
  have e' : (Mᵀ * M) *ᵥ d = d i ^ 2 • d := by
    unfold M
    rw [← mulVec_mulVec,e,mulVec_smul,← B.left_dual,e,smul_smul,pow_two]
    rw [show d (B.dual i) = d i from B.fpWeights.dual i]
  have ha (k j : I) : 0 ≤ (Mᵀ * M) k j :=
    sum_nonneg fun _ _ => mul_nonneg (B.coeff_nonneg _ _ _) (B.coeff_nonneg _ _ _)
  have h := spectralRadius_eq_of_positive_vector _ ha B.fpWeights.pos e'
  have hc : (Mᵀ * M).map Complex.ofReal =
      star (M.map Complex.ofReal) * M.map Complex.ofReal := by
    ext k j
    simp [Matrix.mul_apply,star_eq_conjTranspose]
  rw [hc] at h
  unfold dimension
  rw [← CStarAlgebra.sqrt_toReal_spectralRadius_star_mul_self_eq_norm,h,
    Real.sqrt_sq (B.fpWeights.pos i).le]

theorem dimension_mul (i j : I) :
    B.dimension i * B.dimension j = ∑ k, B.coeff i j k * B.dimension k := by
  simp_rw [B.dimension_eq]
  exact B.fpWeights_multiplicative i j

theorem dimension_dual (i : I) : B.dimension (B.dual i) = B.dimension i := by
  rw [B.dimension_eq,B.dimension_eq,B.fpWeights.dual]

theorem dimension_ge_one (i : I) : 1 ≤ B.dimension i := by
  rw [B.dimension_eq]
  exact B.fpWeights_multiplicative.one_le i

end CatLib.FusionAlgebraBasis
