/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:52:31 +08:00
-/
module

public import CatLib.FusionCategory.Obstruction.UnitarySchur
public import CatLib.FusionRing.Analysis.TripleTest

/-! # The quantum Schur inequality in function coordinates

Liu, Palcoux and Wu, Proposition 7.7. The unitary conclusion is
transported through the three-function criterion of Proposition 3.6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory BasedRingData
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
variable {C I A : Type*} [Category* C] [UnitaryFusionCategory C]
  [Fintype I] [Ring A] {B : BasedRingData I A} (Q : Categorification B ℂ C)

theorem Categorification.unitary_triple_integral (x y z : I → ℂ) :
    let := B.integralStar
    let := complexStarModule (A := A)
    let P := B.fusionBialgebra Q.isUnital
    let J := fun f => P.fourier.symm (star (P.fourier f))
    0 ≤ P.integral (P.convolution (J x) x * P.convolution (J y) y * P.convolution (J z) z) := by
  let := B.integralStar
  let := complexStarModule (A := A)
  exact (B.fusionBialgebra Q.isUnital).dualSchur_iff_convolution.mp Q.unitaryFusion_dualSchur x y z

end CatLib
