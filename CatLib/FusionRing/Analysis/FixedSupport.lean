/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:13:07 +08:00
-/
module

public import CatLib.FusionRing.Analysis.ProjectionTransport

/-! # Support of the range of a convolution idempotent

A complex fixed vector need not be nonnegative. The pointwise
modulus is subinvariant, and equality of the integrals forces
invariance. Consequently the range projection is fixed as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*}

def modulus (x : I → ℂ) (i : I) : ℂ := ‖x i‖

theorem modulus_nonneg (x : I → ℂ) : 0 ≤ modulus x :=
  fun _ => Complex.zero_le_real.mpr (norm_nonneg _)

theorem modulus_norm (x : I → ℂ) (i : I) : ‖modulus x i‖ = ‖x i‖ :=
  Complex.norm_of_nonneg (norm_nonneg _)

theorem modulus_support (x : I → ℂ) : Function.support (modulus x) = Function.support x := by
  ext i
  simp [modulus]

variable [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

theorem modulus_bound (x : I → ℂ) {y : I → ℂ} (hy : 0 ≤ y) :
    modulus (P.convolution x y) ≤ P.convolution (modulus x) y := by
  intro i
  have h := P.convolution_bound x y i
  have e := P.convolution_bound_eq (modulus_nonneg x) hy i
  simp only [modulus_norm] at e
  have n := P.convolution_nonneg (modulus_nonneg x) hy i
  rw [modulus,Complex.le_def,Complex.ofReal_re,Complex.ofReal_im,← norm_eq_re n]
  exact ⟨le_of_mul_le_mul_left (h.trans_eq e.symm) (P.measure_pos i),
    (Complex.nonneg_iff.mp n).2⟩

theorem lpNorm_modulus (x : I → ℂ) : P.lpNorm 1 (modulus x) = P.lpNorm 1 x := by
  simp only [P.lpNorm_one,modulus_norm]

variable {P} (m : P.weights.Multiplicative) {p : I → ℂ} (hp : IsStarProjection p)
include m hp

theorem modulus_fixed {x : I → ℂ} (e : P.convolution x p = (P.size p : ℂ) • x) :
    P.convolution (modulus x) p = (P.size p : ℂ) • modulus x := by
  have sp : 0 ≤ P.size p := P.lpNorm_one_nonneg _
  have eq : modulus (P.convolution x p) = (P.size p : ℂ) • modulus x := by
    rw [e]
    ext1 i
    rw [modulus,Pi.smul_apply,norm_smul,Complex.norm_of_nonneg sp,
      Complex.ofReal_mul,Pi.smul_apply,smul_eq_mul,modulus]
  rw [← eq]
  symm
  apply P.eq_of_lpNorm_one (modulus_nonneg _) (P.modulus_bound x (projection_nonneg hp))
  rw [eq,P.lpNorm_one_smul sp,P.convolution_l1_eq m (modulus_nonneg x) (projection_nonneg hp),
    P.size_projection hp]

theorem support_fixed {x : I → ℂ} (e : P.convolution x p = (P.size p : ℂ) • x) :
    P.convolution (supportProj x) p = (P.size p : ℂ) • supportProj x := by
  have h : IsStarProjection (supportProj x) := indicator_projection _
  apply convolution_eq_of_support m h hp h rfl
  have a : Function.support (supportProj x) ⊆ Function.support (modulus x) := by
    rw [supportProj_support,modulus_support]
  refine (P.convolution_support_le (modulus_nonneg x) (projection_nonneg hp)
    a (Set.Subset.refl _)).trans ?_
  rw [modulus_fixed m hp e,supportProj_support,← modulus_support x]
  intro i n
  change (P.size p : ℂ) • modulus x i ≠ 0 at n
  exact fun z => n (by rw [z,smul_zero])

omit hp in
theorem range_fixed (h : P.Biprojection p) (x : I → ℂ) :
    P.convolution (supportProj (P.convolution x p)) p =
      (P.size p : ℂ) • supportProj (P.convolution x p) := by
  apply support_fixed m h.projection
  rw [P.convolution_assoc,h.convolution,P.convolution_smul]

end CatLib.FusionBialgebra
