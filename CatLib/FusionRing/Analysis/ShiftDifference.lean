/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:35:59 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Shifts

/-! # A sum-set criterion for translates of a biprojection -/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {d : I → ℂ} (m : P.weights.Multiplicative)
    (hd : IsStarProjection d) (n : d ≠ 0)
include m hd n

theorem rightShift_of_difference (h : P.size (P.convolution d (P.adjoint d)) = P.size d) :
    P.RightShift (supportProj (P.convolution d (P.adjoint d))) d := by
  let b := supportProj (P.convolution d (P.adjoint d))
  have hb : IsStarProjection b := indicator_projection _
  have e : P.size b = P.size d := (P.size_supportProj _).trans h
  have nb : b ≠ 0 := fun z => (P.size_pos n).ne' (by
    rw [← e,P.size_projection hb,z,P.lpNorm_one]
    simp)
  have a : P.convolution d (P.adjoint d) = (P.size d : ℂ) • b := by
    rw [sum_set_eq m hd (P.adjoint_projection hd) h,P.size_adjoint]
  have t := reverse_convolution m hd (P.adjoint_projection hd) hb e.symm (by
    rw [P.size_adjoint]; exact a)
  rw [P.adjoint_adjoint,P.size_adjoint] at t
  refine ⟨biprojection_iff.mpr ⟨hb,nb,?_,?_⟩,hd,e,by rw [e,t]⟩
  · have u := congrArg P.adjoint a
    rw [P.adjoint_convolution,P.adjoint_adjoint,P.adjoint_smul,Complex.star_def,
      Complex.conj_ofReal,a] at u
    exact (smul_right_injective _ (P.size_ne n) u).symm
  · rw [e]
    apply smul_right_injective _ (P.size_ne n)
    dsimp only
    rw [← P.convolution_smul,← a,← P.convolution_assoc,t,P.smul_convolution,a]

theorem shift_iff_difference :
    (∃ b, P.RightShift b d) ↔ P.size (P.convolution d (P.adjoint d)) = P.size d := by
  refine ⟨?_,fun h => ⟨_,rightShift_of_difference m hd n h⟩⟩
  rintro ⟨b,h⟩
  rw [h.difference m,← h.mass,size,supportProj_smul (P.size_ne h.base.nonzero)]
  rfl

end CatLib.FusionBialgebra
