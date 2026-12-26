/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The exponent of a semisimple complex Hopf algebra divides the cube of its dimension: proof.
-/
public import CatLib.HopfAlgebra.ExponentCube
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
/-!
# The cube bound on the exponent

The proof of the theorem of Etingof and Gelaki, through the Drinfeld element of the double.
-/

open Coalgebra

namespace Hopf

/-- **The cube bound of Etingof and Gelaki.** The exponent of a semisimple complex Hopf algebra
of finite dimension is finite and divides the cube of the dimension.

Route: as published, by the Drinfeld element `u` of the double. Larson–Radford is
`Hopf.isInvolutory_of_isSemisimpleRing`; the double is then semisimple by
`Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory`; that `u ^ m = 1` makes the `m`-th
Sweedler power trivial is `Hopf.DrinfeldDouble.convPow_id_eq_one_of_pow_drinfeldElement`. The
dimension of a simple module of the double divides that of the algebra, as factorizability gives
`Hopf.IsFactorizable.sq_finrank_dvd`. The lemma `det (u | V) ^ (d ^ 2) = 1` is
`Hopf.DrinfeldDouble.det_apply_drinfeldElement_pow_sq`, from
`Hopf.det_pairRep_pow_of_rTensor_comul` and Drinfeld's formula
`Hopf.IsUniversalRMatrix.comul_drinfeldElement_mul`. -/
theorem exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_cube_proved
    {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H] :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ h : H, sweedlerPower ℂ H n h = counit (R := ℂ) h • (1 : H)) ∧
      exponent ℂ H ∣ Module.finrank ℂ H ^ 3 :=
  exponent_dvd_finrank_cube_of_isSemisimpleRing

end Hopf
