/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:14:46 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Shifts
public import CatLib.FusionRing.Analysis.FixedSupport

/-! # The exact inverse sum-set theorem

Liu–Palcoux–Wu, Theorem 6.17. Equality of masses is equivalent to
containment of the differences of the second projection in the
stabilizer of the first. This constructs the desired biprojection
without a spectral limit.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {p q b : I → ℂ}
    (m : P.weights.Multiplicative) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (nq : q ≠ 0)
include m hp hq nq

theorem sum_set_eq_iff_stabilizer :
    P.size (P.convolution p q) = P.size p ↔
      Function.support (P.convolution q (P.adjoint q)) ⊆ P.rightStabilizer p := by
  have hq' := P.adjoint_projection hq
  have aq := projection_nonneg hq
  have aq' := projection_nonneg hq'
  have ap := projection_nonneg hp
  have nr : P.adjoint q ≠ 0 := fun e => nq (by
    rw [← P.adjoint_adjoint q,e]; simp [adjoint])
  rw [← P.stabilizes_iff ap (P.convolution_nonneg aq aq'),← P.convolution_assoc]
  let r := supportProj (P.convolution p q)
  have hr : IsStarProjection r := indicator_projection _
  have sr : P.size r = P.size (P.convolution p q) := P.size_supportProj _
  constructor
  · intro e
    have c := sum_set_eq m hp hq e
    have rev := reverse_convolution m hp hq hr (sr.trans e).symm c
    change P.convolution p q = (P.size q : ℂ) • r at c
    rw [c,P.smul_convolution,rev,support_smul (P.size_ne nq),support_smul (P.size_ne nq)]
  intro t
  apply le_antisymm _ (sum_set_left m hp hq nq)
  rw [← sr]
  refine (sum_set_left m hr hq' nr).trans (P.size_mono ?_)
  exact (P.convolution_support_le (P.convolution_nonneg ap aq) aq'
    (supportProj_support _).le (Set.Subset.refl _)).trans t

omit hp in
theorem shift_of_difference (hb : P.Biprojection b)
    (t : Function.support (P.convolution q (P.adjoint q)) ⊆ Function.support b) :
    P.RightShift b (supportProj (P.convolution b q)) ∧ q ≤ supportProj (P.convolution b q) := by
  have h := hb.projection
  have f : b ≤ indicator (P.rightStabilizer b) :=
    (stabilizer_maximal m h h).mp hb.convolution
  have v := (projection_le_iff h (indicator_projection _)).mp f
  rw [support_indicator] at v
  have e := (sum_set_eq_iff_stabilizer m h hq nq).mpr (t.trans v)
  have c := sum_set_eq m h hq e
  have r : IsStarProjection (supportProj (P.convolution b q)) := indicator_projection _
  refine ⟨⟨hb,r,by rw [P.size_supportProj,e],?_⟩,?_⟩
  · apply smul_right_injective _ (P.size_ne nq)
    dsimp only
    rw [← P.convolution_smul,← c,← P.convolution_assoc,hb.convolution,P.smul_convolution,
      smul_comm (P.size q : ℂ),← c]
  · rw [projection_le_iff hq r,supportProj_support]
    intro i hi
    exact (P.convolution_ne_iff (projection_nonneg h) (projection_nonneg hq) i).mpr
      ⟨P.unit,i,by rw [hb.unit]; exact one_ne_zero,hi,P.kernel_unit_left_pos _⟩

theorem sum_set_eq_iff_shift (np : p ≠ 0) :
    P.size (P.convolution p q) = P.size p ↔
      ∃ b d, P.RightShift b d ∧ q ≤ d ∧ ∃ x ≠ 0, p = supportProj (P.convolution x b) := by
  rw [sum_set_eq_iff_stabilizer m hp hq nq]
  constructor
  · intro t
    have hb := stabilizer_biprojection m hp
    obtain ⟨s,e⟩ := shift_of_difference m hq nq hb (t.trans (support_indicator _).ge)
    refine ⟨_,_,s,e,p,np,?_⟩
    rw [stabilizer_fixes m hp,supportProj_smul (P.size_ne hb.nonzero),supportProj_eq hp]
  rintro ⟨b,d,hd,le,x,_,hx⟩
  have r : P.convolution p b = (P.size b : ℂ) • p := by
    rw [hx]
    exact range_fixed m hd.base _
  have u := (projection_le_iff hd.base.projection (indicator_projection _)).mp
    ((stabilizer_maximal m hp hd.base.projection).mp r)
  rw [support_indicator] at u
  have l := (projection_le_iff hq hd.projection).mp le
  have v : Function.support (P.adjoint q) ⊆ Function.support (P.adjoint d) :=
    fun i hi => (P.adjoint_support _ _).mpr (l ((P.adjoint_support _ i).mp hi))
  refine (P.convolution_support_le (projection_nonneg hd.projection)
    (projection_nonneg (P.adjoint_projection hd.projection)) l v).trans ?_
  rw [hd.difference m,support_smul (P.size_ne hd.base.nonzero)]
  exact u

/-- The three conditions in the exact inverse sum-set theorem. -/
theorem inverse_sum_set (np : p ≠ 0) :
    List.TFAE [P.size (P.convolution p q) = P.size p,
      IsStarProjection ((P.size q : ℂ)⁻¹ • P.convolution p q),
      ∃ b d, P.RightShift b d ∧ q ≤ d ∧ ∃ x ≠ 0, p = supportProj (P.convolution x b)] := by
  tfae_have 1 ↔ 2 := sum_set_eq_iff m hp hq nq
  tfae_have 1 ↔ 3 := sum_set_eq_iff_shift m hp hq nq np
  tfae_finish

end CatLib.FusionBialgebra
