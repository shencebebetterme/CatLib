/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:06:24 +08:00
-/
module

public import CatLib.FusionRing.Analysis.CoefficientBounds
public import CatLib.FusionRing.Analysis.BasedDualJones

/-! # Multiplicity bounds for fusion rings

Proposition 2.1 of Etingof, Nikshych and Ostrik, also Proposition
8.1 of Liu, Palcoux and Wu. Here `N` is the integer-valued structure
constant of the original ring and `d` is its Frobenius–Perron dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A) (u : B.IsUnital)
local notation "d" => (fun i => B.fpDim (B.basis i))
local notation "N" => B.coeff
include u

theorem coeff_square_sum (i j : I) :
    ∑ k, (N i j k : ℝ)^2 ≤ min (d i ^ 2) (d j ^ 2) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  simpa only [B.fusionBialgebra_coeff,B.fusionBialgebra_dimension] using
    (B.fusionBialgebra u).fusionBasis.coeff_square_sum i j

theorem coeff_le_ratio (i j k : I) : (N i j k : ℝ) ≤ d i * d j / d k := by
  let := B.integralStar
  let := complexStarModule (A := A)
  simpa only [B.fusionBialgebra_coeff,B.fusionBialgebra_dimension] using
    (B.fusionBialgebra u).fusionBasis.coeff_le_ratio i j k

theorem coeff_rpow (i j k : I) {t : ℝ} (ht : 1 ≤ t) :
    (N i j k : ℝ) ≤ d k * (d i / d j) ^ ((2-t)/t) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  simpa only [B.fusionBialgebra_coeff,B.fusionBialgebra_dimension] using
    (B.fusionBialgebra u).fusionBasis.coeff_rpow i j k ht

theorem coeff_le_min (i j k : I) : (N i j k : ℝ) ≤ min (d i) (min (d j) (d k)) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  simpa only [B.fusionBialgebra_coeff,B.fusionBialgebra_dimension] using
    (B.fusionBialgebra u).fusionBasis.coeff_le_min i j k

theorem coeff_overlap (i j k l : I) :
    ∑ s, (N i j s : ℝ) * (N k l s : ℝ) ≤ min (min (d i * d j) (d k * d l))
      (min (min (d i * d k) (d i * d l)) (min (d j * d k) (d j * d l))) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  simpa only [B.fusionBialgebra_coeff,B.fusionBialgebra_dimension] using
    (B.fusionBialgebra u).fusionBasis.coeff_overlap i j k l

end CatLib.BasedRingData
