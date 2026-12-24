/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:48:02 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Convolution

/-! # Recovering a canonical fusion bialgebra from its convolution

On a fixed function algebra, the convolution determines the unit
atom, duality, both traces and the Fourier transform up to unique
star algebra isomorphism on the other side. The weights need not
be multiplicative.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A B : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
  {P : FusionBialgebra I A} {Q : FusionBialgebra I B} (h : P.convolution = Q.convolution)

include h

theorem unit_eq_of_convolution : P.unit = Q.unit := by
  have e : point P.unit = point Q.unit := by
    rw [← P.convolution_unit (point Q.unit),h,Q.unit_convolution]
  by_contra n
  simpa [point_apply,n] using congrFun e P.unit

theorem dual_eq_of_convolution : P.dual = Q.dual := by
  ext i
  by_contra n
  obtain ⟨j,hj⟩ := Q.dual.surjective (P.dual i)
  have d : i ≠ j := fun t => n (t.symm ▸ hj.symm)
  have e := P.convolution_at_unit (point i) (point i)
  rw [P.adjoint_point,unit_eq_of_convolution h,h,← hj,← Q.adjoint_point,
    Q.convolution_at_unit] at e
  rw [point_star,point_star,point_mul,point_mul,point_self,one_smul] at e
  rw [point_apply,ite_eq_right d,zero_smul,map_zero,← P.measure_integral] at e
  exact P.measure_ne i e.symm

theorem adjoint_eq_of_convolution : P.adjoint = Q.adjoint := by
  funext x i
  rw [P.adjoint_apply,Q.adjoint_apply,dual_eq_of_convolution h]

theorem integral_eq_of_convolution : P.integral = Q.integral := by
  apply LinearMap.ext
  intro x
  have e := P.convolution_at_unit 1 x
  rw [unit_eq_of_convolution h,h,adjoint_eq_of_convolution h,Q.convolution_at_unit,
    star_one,one_mul] at e
  exact e.symm

/-- The unique star algebra equivalence intertwining the two Fourier maps. -/
def convolutionEquiv : A ≃⋆ₐ[ℂ] B where
  toEquiv := (P.fourier.symm.trans Q.fourier).toEquiv
  map_add' := map_add (P.fourier.symm.trans Q.fourier)
  map_smul' := map_smul (P.fourier.symm.trans Q.fourier)
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := P.fourier.surjective x
    obtain ⟨y,rfl⟩ := P.fourier.surjective y
    change Q.fourier (P.convolution x y) = Q.fourier (P.fourier.symm _) * Q.fourier (P.fourier.symm _)
    rw [h,Q.fourier_convolution,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  map_star' x := by
    obtain ⟨x,rfl⟩ := P.fourier.surjective x
    change Q.fourier (P.adjoint x) = star (Q.fourier (P.fourier.symm _))
    rw [adjoint_eq_of_convolution h,Q.fourier_adjoint,LinearEquiv.symm_apply_apply]

theorem convolutionEquiv_fourier (x : I → ℂ) :
    convolutionEquiv h (P.fourier x) = Q.fourier x :=
  congrArg Q.fourier (P.fourier.symm_apply_apply x)

theorem convolutionEquiv_trace (x : A) : Q.trace (convolutionEquiv h x) = P.trace x := by
  obtain ⟨y,rfl⟩ := P.fourier.surjective x
  rw [convolutionEquiv_fourier,Q.trace_fourier,P.trace_fourier,unit_eq_of_convolution h]

theorem convolutionEquiv_unique (e : A ≃⋆ₐ[ℂ] B) (w : ∀ f, e (P.fourier f) = Q.fourier f) :
    e = convolutionEquiv h := by
  ext1 x
  obtain ⟨y,rfl⟩ := P.fourier.surjective x
  rw [convolutionEquiv_fourier,w]

end CatLib.FusionBialgebra
