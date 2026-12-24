/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:53:42 +08:00
-/
module

public import CatLib.FusionRing.Analysis.DualJones
public import CatLib.FusionRing.Analysis.DensityTest

/-! # The dual Jones projection of a fusion ring

For the standard Fourier transform of a unital based ring, the
canonical weights are the Frobenius–Perron dimensions. The normalized
atoms have the original fusion coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A) (u : B.IsUnital)

theorem fusionBialgebra_basis :
    let := B.integralStar
    let := complexStarModule (A := A)
    (B.fusionBialgebra u).fusionBasis.basis = B.basis.baseChange ℂ := by
  let := B.integralStar
  let := complexStarModule (A := A)
  apply DFunLike.ext
  intro i
  exact ((B.fusionBialgebra u).atomBasis_apply i).trans (B.fusionBialgebra_atom u i)

theorem fusionBialgebra_coeff (i j k : I) :
    let := B.integralStar
    let := complexStarModule (A := A)
    (B.fusionBialgebra u).fusionBasis.coeff i j k = (B.coeff i j k : ℝ) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  dsimp only
  rw [FusionAlgebraBasis.coeff,B.fusionBialgebra_basis]
  simp [Module.Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,PositiveBasis.coeff]

theorem fusionBialgebra_multiplicative :
    let := B.integralStar
    let := complexStarModule (A := A)
    (B.fusionBialgebra u).weights.Multiplicative := by
  let := B.integralStar
  let := complexStarModule (A := A)
  dsimp only
  intro i j
  simp only [FusionBialgebra.weights,B.fusionBialgebra_coeff,B.fusionBialgebra_weight]
  have e : B.fpDim (B.basis i * B.basis j) = B.fpDim (B.basis i) * B.fpDim (B.basis j) :=
    map_mul (B.fpDimRingHom u (B.isTransitive_of_unital u)) _ _
  rw [← e]
  conv_lhs => rw [← B.basis.sum_repr (B.basis i * B.basis j)]
  rw [map_sum]
  simp_rw [LinearMap.map_smul]
  simp only [zsmul_eq_mul,PositiveBasis.coeff]

theorem fusionBialgebra_dualJones :
    let := B.integralStar
    let := complexStarModule (A := A)
    (B.fusionBialgebra u).HasDualJones := by
  let := B.integralStar
  let := complexStarModule (A := A)
  exact (B.fusionBialgebra u).dualJones_of_multiplicative (B.fusionBialgebra_multiplicative u)

theorem fusionBialgebra_dimension (i : I) :
    let := B.integralStar
    let := complexStarModule (A := A)
    (B.fusionBialgebra u).fusionBasis.dimension i = B.fpDim (B.basis i) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  exact (((B.fusionBialgebra u).dualJones_iff.mp (B.fusionBialgebra_dualJones u)) i).symm.trans
    (B.fusionBialgebra_weight u i)

end CatLib.BasedRingData
