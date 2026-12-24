/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:15:38 +08:00
-/
module

public import CatLib.FusionRing.Analysis.InverseSumSet
public import CatLib.FusionRing.Analysis.BasedDualJones

/-! # Young and sum-set theorems for fusion rings

In the original construction from a nonnegative real fusion basis
or a unital based ring there is no hypothesis to check on the weights.
The exponents of `lpNorm` are reciprocals, with zero denoting infinity.
-/

@[expose] public section
noncomputable section
namespace CatLib
open FusionBialgebra
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I A : Type*} [Fintype I] [Ring A]

namespace FusionAlgebraBasis
variable [Algebra ℂ A] [StarRing A] [StarModule ℂ A] (B : FusionAlgebraBasis I A)

theorem fourierPair_multiplicative : B.fourierPair.weights.Multiplicative :=
  B.fourierPair.multiplicative_iff_norm.mpr
    (B.fourierPair.dualJones_iff.mp B.fourierPair_dualJones)

theorem young : B.fourierPair.Young 1 :=
  B.fourierPair.young_of_multiplicative B.fourierPair_multiplicative

theorem sum_set {x y : I → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    max (B.fourierPair.size x) (B.fourierPair.size y) ≤
      B.fourierPair.size (B.fourierPair.convolution (supportProj x) (supportProj y)) :=
  FusionBialgebra.sum_set B.fourierPair_multiplicative hx hy

end FusionAlgebraBasis

namespace BasedRingData
variable (B : BasedRingData I A) (u : B.IsUnital)

theorem young :
    let := B.integralStar
    let := complexStarModule (A := A)
    (B.fusionBialgebra u).Young 1 := by
  let := B.integralStar
  let := complexStarModule (A := A)
  exact (B.fusionBialgebra u).young_of_multiplicative (B.fusionBialgebra_multiplicative u)

theorem sum_set {x y : I → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let := B.integralStar
    let := complexStarModule (A := A)
    let P := B.fusionBialgebra u
    max (P.size x) (P.size y) ≤ P.size (P.convolution (supportProj x) (supportProj y)) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  exact FusionBialgebra.sum_set (B.fusionBialgebra_multiplicative u) hx hy

theorem inverse_sum_set {p q : I → ℂ} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (np : p ≠ 0) (nq : q ≠ 0) :
    let := B.integralStar
    let := complexStarModule (A := A)
    let P := B.fusionBialgebra u
    List.TFAE [P.size (P.convolution p q) = P.size p,
      IsStarProjection ((P.size q : ℂ)⁻¹ • P.convolution p q),
      ∃ b d, P.RightShift b d ∧ q ≤ d ∧ ∃ x ≠ 0, p = supportProj (P.convolution x b)] := by
  let := B.integralStar
  let := complexStarModule (A := A)
  exact FusionBialgebra.inverse_sum_set (B.fusionBialgebra_multiplicative u) hp hq nq np

end BasedRingData
end CatLib
