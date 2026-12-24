/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:39:51 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Atoms
public import CatLib.FusionRing.Analysis.Schur
public import CatLib.FusionRing.Analysis.IrreducibleTest

/-! # Dual Schur positivity in terms of densities on the fusion algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped ComplexOrder Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace FusionBialgebra
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (P : FusionBialgebra I A)

def conjugate (x : A) := P.fourier (star (P.fourier.symm x))

theorem conjugate_conjugate (x : A) : P.conjugate (P.conjugate x) = x := by
  simp only [conjugate,LinearEquiv.symm_apply_apply,star_star,LinearEquiv.apply_symm_apply]

theorem integral_conjugate (x y z : A) :
    P.integral (P.squareFunction (P.conjugate x) * P.squareFunction (P.conjugate y) *
      P.squareFunction (P.conjugate z)) =
      ∑ i, P.trace (star x * x * P.atom i) * P.trace (star y * y * P.atom i) *
        P.trace (star z * z * P.atom i) * (P.weight i : ℂ)⁻¹ := by
  rw [P.integral_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [conjugate,← P.star_squareFunction,Pi.mul_apply,Pi.star_apply,P.atom_square]
  have := P.weight_ne_zero i
  field_simp

theorem dualSchur_iff_density :
    P.DualSchur ↔ ∀ x y z : A, 0 ≤
      ∑ i, P.trace (star x * x * P.atom i) * P.trace (star y * y * P.atom i) *
        P.trace (star z * z * P.atom i) * (P.weight i : ℂ)⁻¹ := by
  rw [P.dualSchur_iff_integral]
  constructor
  · intro h x y z
    rw [← P.integral_conjugate]
    apply h
  · intro h x y z
    have k := h (P.conjugate x) (P.conjugate y) (P.conjugate z)
    rwa [← P.integral_conjugate,P.conjugate_conjugate,P.conjugate_conjugate,
      P.conjugate_conjugate] at k

/-- Liu, Palcoux and Wu, Proposition 8.3, for an arbitrary canonical
fusion bialgebra. The dimension parameter is the positive square root
of the mass of the corresponding point projection. -/
theorem dualSchur_iff_irreducible :
    P.DualSchur ↔ IsPositiveTrace.IrreducibleTriples P.atom
      (fun i => (P.weight i : ℂ)⁻¹) := by
  let := Module.Finite.equiv P.fourier
  exact P.dualSchur_iff_density.trans
    (P.trace_positive.irreducibleTriples_iff P.atom _).symm

end FusionBialgebra

namespace BasedRingData
open FusionBialgebra
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A) (u : B.IsUnital)
local notation "d" => (fun i => B.fpDim (B.basis i))

theorem fusionBialgebra_weight (i : I) :
    let := B.integralStar
    let := complexStarModule (A := A)
    (B.fusionBialgebra u).weight i = d i := by
  let := B.integralStar
  let := complexStarModule (A := A)
  change Real.sqrt (B.weightedIntegral (point i)).re = _
  have k : B.weightedIntegral (point i) = (d i : ℂ)^2 := by
    change (∑ j, (d j : ℂ)^2 * point i j) = _
    simp [point_apply]
  rw [k,← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (B.weight_pos i u).le]

theorem fusionBialgebra_atom (i : I) :
    let := B.integralStar
    let := complexStarModule (A := A)
    (B.fusionBialgebra u).atom i = (B.basis.baseChange ℂ) i := by
  let := B.integralStar
  let := complexStarModule (A := A)
  dsimp only
  rw [atom,fusionBialgebra_weight]
  change (d i : ℂ)⁻¹ • B.fourier u (point i) = _
  rw [B.fourier_apply,Finset.sum_eq_single i]
  · rw [point_self,mul_one,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (B.weight_pos i u).ne')]
  · intro j _ h; simp [point_apply,h]
  · simp

/-- Equation (20) on the complexified fusion ring. The tests only
quantify over irreducible unital star representations. -/
theorem dualSchur_iff_irreducible :
    let := B.integralStar
    B.HasDualSchur u ↔ IsPositiveTrace.IrreducibleTriples (B.basis.baseChange ℂ)
      (fun i => (d i : ℂ)⁻¹) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  have at' : (B.fusionBialgebra u).atom = (B.basis.baseChange ℂ) :=
    funext (B.fusionBialgebra_atom u)
  simpa only [HasDualSchur,at', B.fusionBialgebra_weight] using
    (B.fusionBialgebra u).dualSchur_iff_irreducible

end BasedRingData
end CatLib
