/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:43:20 +08:00
-/
module

public import CatLib.LieTheory.LieGroups
public import Mathlib.Algebra.Lie.Abelian

/-! # The sign of the bracket of right-invariant fields -/

@[expose] public section
namespace CatLib.LieTheory
open VectorField
open scoped Manifold

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
set_option backward.isDefEq.respectTransparency false

section
variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I (minSmoothness 𝕜 3) G]

/-- Differentiate the constant product of a variable with its inverse. -/
theorem inversion_at_one (v : GroupLieAlgebra I G) :
    mfderiv I I (fun x : G => x⁻¹) 1 v = -v := by
  have M : minSmoothness 𝕜 3 ≠ 0 := (lt_of_lt_of_le (by simp) le_minSmoothness).ne'
  have hi := (contMDiff_inv (G := G) I (minSmoothness 𝕜 3)).mdifferentiable M
  have hm := (contMDiff_mul (G := G) I (minSmoothness 𝕜 3)).mdifferentiable M
  have e : (fun p : G × G => p.1 * p.2) ∘ (fun x : G => (x, x⁻¹)) = fun _ => 1 := by
    ext x; simp
  have h := congrArg (fun f : G → G => (mfderiv I I f 1 v : E)) e
  erw [mfderiv_comp (I' := I.prod I) _ (hm _) (mdifferentiableAt_id.prodMk (hi _)),
    ContinuousLinearMap.comp_apply, mfderiv_prod_eq_add_apply (hm _),
    mfderiv_prodMk mdifferentiableAt_id (hi _), mfderiv_const] at h
  simp +instances [mfderiv_id] at h
  change (mfderiv I I (fun z : G => z * (1 : G)⁻¹) 1 v : E) +
    (mfderiv I I (fun z : G => 1 * z) (1 : G)⁻¹ (mfderiv I I (fun x : G => x⁻¹) 1 v) : E) = 0 at h
  erw [show (fun z : G => z * (1 : G)⁻¹) = id by ext; simp,
    show (fun z : G => 1 * z) = id from funext one_mul, mfderiv_id, mfderiv_id] at h
  exact eq_neg_of_add_eq_zero_right h

theorem inverse_mfderiv_inversion (g : G) :
    (mfderiv I I (fun x : G => x⁻¹) g).inverse = mfderiv I I (fun x : G => x⁻¹) g⁻¹ := by
  have M : minSmoothness 𝕜 3 ≠ 0 := (lt_of_lt_of_le (by simp) le_minSmoothness).ne'
  have hi := (contMDiff_inv (G := G) I (minSmoothness 𝕜 3)).mdifferentiable M
  have h (x : G) : mfderiv I I ((fun y : G => y⁻¹) ∘ (fun y : G => y⁻¹)) x =
      ContinuousLinearMap.id _ _ := by
    rw [show (fun y : G => y⁻¹) ∘ (fun y : G => y⁻¹) = id by ext; simp, mfderiv_id]
  have h₁ := h g
  have h₂ := h g⁻¹
  rw [mfderiv_comp (I' := I) _ (hi _) (hi _)] at h₁ h₂
  rw [inv_inv] at h₂
  exact ContinuousLinearMap.inverse_eq h₂ h₁

/-- Inversion interchanges left and right translation and reverses the initial velocity. -/
theorem inversion_pullback (v : GroupLieAlgebra I G) :
    mpullback I I (fun g : G => g⁻¹) (mulInvariantVectorField v) = rightInvariantField (-v) := by
  have M : minSmoothness 𝕜 3 ≠ 0 := (lt_of_lt_of_le (by simp) le_minSmoothness).ne'
  have hi := (contMDiff_inv (G := G) I (minSmoothness 𝕜 3)).mdifferentiable M
  funext g
  have e : (fun y : G => y⁻¹) ∘ (g⁻¹ * ·) = (· * g) ∘ (fun y : G => y⁻¹) := by
    ext; simp
  have h := congrArg (fun f : G → G => (mfderiv I I f 1 v : E)) e
  erw [mfderiv_comp (I' := I) _ (hi _) (contMDiff_mul_left.contMDiffAt.mdifferentiableAt M),
    mfderiv_comp (I' := I) _ (contMDiff_mul_right.contMDiffAt.mdifferentiableAt M) (hi _)] at h
  change (mfderiv I I (fun y : G => y⁻¹) (g⁻¹ * 1) (mulInvariantVectorField v g⁻¹) : E) =
    (mfderiv I I (· * g) (1 : G)⁻¹ (mfderiv I I (fun x : G => x⁻¹) 1 v) : E) at h
  erw [inversion_at_one, inv_one, mul_one] at h
  simp only [mpullback, inverse_mfderiv_inversion, mulInvariantVectorField, rightInvariantField]
  exact h

variable [CompleteSpace E]

/-- With Mathlib's vector field bracket, evaluation on right-invariant
fields gives the opposite of the left-invariant Lie bracket. -/
theorem rightInvariant_bracket (v w : GroupLieAlgebra I G) :
    mlieBracket I (rightInvariantField v) (rightInvariantField w) = rightInvariantField (-⁅v,w⁆) := by
  funext g
  have h := mpullback_mlieBracket (I := I) (I' := I) (x₀ := g)
    (mdifferentiableAt_mulInvariantVectorField (-v)) (mdifferentiableAt_mulInvariantVectorField (-w))
    (contMDiff_inv I (minSmoothness 𝕜 3)).contMDiffAt (minSmoothness_monotone (by norm_cast))
  rw [← mulInvariantVector_mlieBracket, ← GroupLieAlgebra.bracket_def, lie_neg, neg_lie,
    neg_neg, inversion_pullback, inversion_pullback, inversion_pullback, neg_neg, neg_neg] at h
  exact h.symm

end

/-- A commutative Lie group in characteristic zero has abelian Lie algebra. -/
theorem abelian_tangent [CompleteSpace E] [CharZero 𝕜]
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [CommGroup G]
    [LieGroup I (minSmoothness 𝕜 3) G] : IsLieAbelian (GroupLieAlgebra I G) := by
  have eq (v : GroupLieAlgebra I G) : rightInvariantField v = mulInvariantVectorField v := by
    funext g
    unfold rightInvariantField mulInvariantVectorField
    rw [show (· * g) = (g * ·) from funext (fun x => mul_comm x g)]
    rfl
  constructor
  intro v w
  have h := congrFun (rightInvariant_bracket v w) 1
  let : LieGroup I 1 G := LieGroup.of_le (I := I) (n := minSmoothness 𝕜 3)
    (le_trans (by norm_num) le_minSmoothness)
  rw [rightInvariantField_one, eq v, eq w, ← GroupLieAlgebra.bracket_def] at h
  have hh : (2 : 𝕜) • ⁅v,w⁆ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

end CatLib.LieTheory
