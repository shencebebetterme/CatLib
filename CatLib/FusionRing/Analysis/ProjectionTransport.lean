/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:12:00 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FusionSupport

/-! # Equality in the convolution bound for projections

If convolution carries a projection to a projection of the same mass
after normalization, convolution with the adjoint reverses the step.
The complement detects which structure coefficients have to vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {p q r : I → ℂ}

omit [Fintype I] in
theorem projection_eq_one (hp : IsStarProjection p) {i : I} (n : p i ≠ 0) : p i = 1 :=
  (projection_coord hp i).resolve_left n

omit [Fintype I] in
theorem projection_complement (hp : IsStarProjection p) : 0 ≤ 1 - p := by
  intro i
  rcases projection_coord hp i with h | h <;> simp [h]

omit [Fintype I] in
theorem projection_le_iff (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ Function.support p ⊆ Function.support q := by
  conv_lhs => rw [← supportProj_eq hp,← supportProj_eq hq]
  exact indicator_le

omit [Fintype I] in
theorem supportProj_support (x : I → ℂ) :
    Function.support (supportProj x) = Function.support x := support_indicator _

theorem size_supportProj (P : FusionBialgebra I A) (x : I → ℂ) :
    P.size (supportProj x) = P.size x := P.size_projection (indicator_projection _)

theorem size_mono (P : FusionBialgebra I A) {x y : I → ℂ}
    (h : Function.support x ⊆ Function.support y) : P.size x ≤ P.size y :=
  P.lpNorm_one_mono (indicator_nonneg _) (indicator_le.mpr h)

omit [Fintype I] in
theorem support_smul {c : ℂ} (hc : c ≠ 0) (x : I → ℂ) :
    Function.support (c • x) = Function.support x := by
  ext i
  simp [hc]

omit [Fintype I] in
theorem point_projection (i : I) : IsStarProjection (point i) :=
  ⟨show point i * point i = point i by rw [point_mul,point_self,one_smul],point_star i⟩

theorem size_point (P : FusionBialgebra I A) (i : I) : P.size (point i) = P.measure i := by
  rw [P.size_projection (point_projection _),P.lpNorm_point]

theorem adjoint_support (P : FusionBialgebra I A) (x : I → ℂ) (i : I) :
    P.adjoint x i ≠ 0 ↔ x (P.dual i) ≠ 0 := by rw [P.adjoint_apply,star_ne_zero]

variable (m : P.weights.Multiplicative) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hr : IsStarProjection r)
include m hp hq hr

theorem convolution_eq_of_support (h : P.size p = P.size r)
    (e : Function.support (P.convolution p q) ⊆ Function.support r) :
    P.convolution p q = (P.size q : ℂ) • r := by
  have a := P.convolution_nonneg (projection_nonneg hp) (projection_nonneg hq)
  have u : supportProj (P.convolution p q) ≤ r :=
    (supportProj_eq hr) ▸ indicator_le.mpr e
  apply P.eq_of_lpNorm_one a ((le_smul_support a (convolution_projection_norm m hp hq)).trans ?_)
  · rw [P.lpNorm_one_smul (show 0 ≤ P.size q from P.lpNorm_one_nonneg _),
      P.convolution_l1_eq m (projection_nonneg hp) (projection_nonneg hq),
      ← P.size_projection hp,← P.size_projection hq,← P.size_projection hr,h]
  · intro i
    exact mul_le_mul_of_nonneg_left (u i)
      (Complex.zero_le_real.mpr (P.lpNorm_one_nonneg _))

theorem reverse_convolution (h : P.size p = P.size r)
    (e : P.convolution p q = (P.size q : ℂ) • r) :
    P.convolution r (P.adjoint q) = (P.size q : ℂ) • p := by
  have t : P.convolution (1-p) q = (P.size q : ℂ) • (1-r) := by
    rw [convolution,map_sub,sub_mul,map_sub]
    change P.convolution 1 q - P.convolution p q = _
    rw [P.one_convolution m,← P.projection_integral hq,e,smul_sub]
  conv_rhs => rw [← P.size_adjoint q]
  apply convolution_eq_of_support m hr (P.adjoint_projection hq) hp h.symm
  intro k nk
  obtain ⟨i,j,hi,hj,hk⟩ := P.convolution_ne nk
  by_contra n
  have z : p k = 0 := of_not_not n
  have c : (1-p) k ≠ 0 := by simp [z]
  have a := (P.convolution_ne_iff (projection_complement hp) (projection_nonneg hq) i).mpr
    ⟨k,P.dual j,c,(P.adjoint_support _ _).mp hj,by rwa [← P.kernel_right i j k]⟩
  apply a
  rw [t,Pi.smul_apply,Pi.sub_apply,Pi.one_apply,projection_eq_one hr hi,sub_self,smul_zero]

end CatLib.FusionBialgebra
