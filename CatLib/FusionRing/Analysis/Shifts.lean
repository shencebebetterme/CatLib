/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:13:55 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Stabilizer

/-! # Left and right shifts of a biprojection

Liu–Palcoux–Wu, Definition 6.6, Lemma 6.7 and Corollary 6.14.
For multiplicative weights a shift has an opposite stabilizer of
the same mass. This follows directly from the sum-set inequality.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

structure RightShift (b d : I → ℂ) : Prop where
  base : P.Biprojection b
  projection : IsStarProjection d
  mass : P.size b = P.size d
  fixed : P.convolution b d = (P.size b : ℂ) • d

structure LeftShift (b d : I → ℂ) : Prop where
  base : P.Biprojection b
  projection : IsStarProjection d
  mass : P.size b = P.size d
  fixed : P.convolution d b = (P.size b : ℂ) • d

structure DualShift (b : I → ℂ) (q : A) : Prop where
  base : P.Biprojection b
  projection : IsStarProjection q
  mass : P.trace (P.dualProj b) = P.trace q
  fixed : P.dualConvolution q (P.dualProj b) = P.trace (P.dualProj b) • q

variable {P} {b d : I → ℂ}

theorem Biprojection.rightShift (h : P.Biprojection b) : P.RightShift b b :=
  ⟨h,h.projection,rfl,h.convolution⟩

theorem Biprojection.leftShift (h : P.Biprojection b) : P.LeftShift b b :=
  ⟨h,h.projection,rfl,h.convolution⟩

theorem Biprojection.dualShift (h : P.Biprojection b) : P.DualShift b (P.dualProj b) :=
  ⟨h,h.dual_projection,rfl,h.dual_convolution⟩

theorem RightShift.adjoint (h : P.RightShift b d) : P.LeftShift b (P.adjoint d) := by
  refine ⟨h.base,P.adjoint_projection h.projection,by rw [P.size_adjoint,h.mass],?_⟩
  have a := congrArg P.adjoint h.fixed
  rwa [P.adjoint_convolution,h.base.adjoint,P.adjoint_smul,Complex.star_def,
    Complex.conj_ofReal] at a

theorem LeftShift.adjoint (h : P.LeftShift b d) : P.RightShift b (P.adjoint d) := by
  refine ⟨h.base,P.adjoint_projection h.projection,by rw [P.size_adjoint,h.mass],?_⟩
  have a := congrArg P.adjoint h.fixed
  rwa [P.adjoint_convolution,h.base.adjoint,P.adjoint_smul,Complex.star_def,
    Complex.conj_ofReal] at a

theorem RightShift.nonzero (h : P.RightShift b d) : d ≠ 0 := by
  intro z
  have k := h.mass
  rw [P.size_projection h.projection,z,P.lpNorm_one] at k
  exact (P.size_pos h.base.nonzero).ne' (by simpa using k)

theorem LeftShift.nonzero (h : P.LeftShift b d) : d ≠ 0 := by
  intro z
  apply h.adjoint.nonzero
  simp [z,FusionBialgebra.adjoint]

variable (m : P.weights.Multiplicative)
include m

theorem RightShift.difference (h : P.RightShift b d) :
    P.convolution d (P.adjoint d) = (P.size b : ℂ) • b := by
  rw [h.mass]
  exact reverse_convolution m h.base.projection h.projection h.projection h.mass
    (by rw [h.fixed,h.mass])

theorem LeftShift.difference (h : P.LeftShift b d) :
    P.convolution (P.adjoint d) d = (P.size b : ℂ) • b := by
  simpa only [P.adjoint_adjoint] using h.adjoint.difference m

theorem RightShift.opposite (h : P.RightShift b d) :
    P.LeftShift (indicator (P.rightStabilizer d)) d := by
  have ht := stabilizer_biprojection m h.projection
  have f := stabilizer_fixes m h.projection
  refine ⟨ht,h.projection,le_antisymm ?_ ?_,f⟩
  · refine (sum_set_right m h.projection ht.projection h.nonzero).trans_eq ?_
    rw [f,size,supportProj_smul (P.size_ne ht.nonzero)]
    rfl
  · let u := P.convolution (P.adjoint d) d
    have a : Function.support u ⊆ P.rightStabilizer d := by
      rw [← P.stabilizes_iff (projection_nonneg h.projection)
        (P.convolution_nonneg (projection_nonneg (P.adjoint_projection h.projection))
          (projection_nonneg h.projection))]
      rw [← P.convolution_assoc,h.difference m,P.smul_convolution,h.fixed,
        support_smul (P.size_ne h.base.nonzero),support_smul (P.size_ne h.base.nonzero)]
    have s := sum_set_left m (P.adjoint_projection h.projection) h.projection h.nonzero
    rw [P.size_adjoint] at s
    exact s.trans (P.size_mono (a.trans (support_indicator _).ge))

theorem LeftShift.opposite (h : P.LeftShift b d) :
    P.RightShift (indicator (P.rightStabilizer (P.adjoint d))) d := by
  simpa only [P.adjoint_adjoint] using (h.adjoint.opposite m).adjoint

end CatLib.FusionBialgebra
