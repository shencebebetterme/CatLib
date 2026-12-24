/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:12:37 +08:00
-/
module

public import CatLib.FusionRing.Analysis.ProjectionTransport

/-! # The stabilizer of a projection

The atoms whose right action preserves a projection form a
fusion-closed subset. Its indicator is the largest biprojection
fixing the given projection under normalized right convolution.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A) {p q : I → ℂ}

def rightStabilizer (p : I → ℂ) : Set I :=
  {j | Function.support (P.convolution p (point j)) ⊆ Function.support p}

theorem stabilizes_iff (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Function.support (P.convolution p q) ⊆ Function.support p ↔
      Function.support q ⊆ P.rightStabilizer p := by
  constructor
  · intro h j hj
    refine (P.convolution_support_le hp hq (Set.Subset.refl _) ?_).trans h
    rw [support_point,Set.singleton_subset_iff]
    exact hj
  intro h k hk
  obtain ⟨i,j,hi,hj,t⟩ := P.convolution_ne hk
  apply h hj
  exact (P.convolution_ne_iff hp (point_nonneg j) k).mpr
    ⟨i,j,hi,by rw [point_self]; exact one_ne_zero,t⟩

variable {P} (m : P.weights.Multiplicative) (hp : IsStarProjection p)
include m hp

theorem mem_rightStabilizer (j : I) :
    j ∈ P.rightStabilizer p ↔ P.convolution p (point j) = (P.measure j : ℂ) • p := by
  rw [← P.size_point]
  refine ⟨convolution_eq_of_support m hp (point_projection _) hp rfl,?_⟩
  intro h
  change Function.support (P.convolution p (point j)) ⊆ _
  rw [h,support_smul (P.size_ne (point_ne_zero j))]

theorem stabilizer_closed : P.FusionSupport (P.rightStabilizer p) where
  unit := by
    rw [mem_rightStabilizer m hp,P.convolution_unit,P.measure_unit,Complex.ofReal_one,one_smul]
  dual := by
    intro i hi
    have e := reverse_convolution m hp (point_projection i) hp rfl
      (by rw [P.size_point]; exact (mem_rightStabilizer m hp i).mp hi)
    rw [P.adjoint_point,P.size_point] at e
    rw [mem_rightStabilizer m hp,P.measure_dual]
    exact e
  product := by
    intro i j k hi hj hk
    have t : Function.support (P.convolution (point i) (point j)) ⊆ P.rightStabilizer p := by
      rw [← P.stabilizes_iff (projection_nonneg hp)
        (P.convolution_nonneg (point_nonneg i) (point_nonneg j)),← P.convolution_assoc,
        (mem_rightStabilizer m hp i).mp hi,P.smul_convolution,
        support_smul (P.measure_ne _)]
      exact hj
    apply t
    exact (P.convolution_ne_iff (point_nonneg i) (point_nonneg j) k).mpr
      ⟨i,j,by simp,by simp,hk⟩

theorem stabilizer_biprojection : P.Biprojection (indicator (P.rightStabilizer p)) :=
  (stabilizer_closed m hp).biprojection m

theorem stabilizer_fixes :
    P.convolution p (indicator (P.rightStabilizer p)) =
      (P.size (indicator (P.rightStabilizer p)) : ℂ) • p := by
  apply convolution_eq_of_support m hp (indicator_projection _) hp rfl
  rw [P.stabilizes_iff (projection_nonneg hp) (indicator_nonneg _),support_indicator]

theorem stabilizer_maximal (hq : IsStarProjection q) :
    P.convolution p q = (P.size q : ℂ) • p ↔ q ≤ indicator (P.rightStabilizer p) := by
  rw [projection_le_iff hq (indicator_projection _),support_indicator,
    ← P.stabilizes_iff (projection_nonneg hp) (projection_nonneg hq)]
  refine ⟨?_,convolution_eq_of_support m hp hq hp rfl⟩
  intro h i n
  change P.convolution p q i ≠ 0 at n
  rw [h,Pi.smul_apply,smul_eq_mul] at n
  exact right_ne_zero_of_mul n

end CatLib.FusionBialgebra
