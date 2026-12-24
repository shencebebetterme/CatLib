/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:34:36 +08:00
-/
module

public import CatLib.LinearAlgebra.FourierCurve
public import CatLib.LinearAlgebra.SpectralPairing

/-! # Values and boundary derivative of the Fourier curve

Pairing with conjugate spectral powers recovers the quotient of
the two norms. At zero the normalized derivative is the sum of
the entropies with its Hilbert–Schmidt scaling term.
-/

@[expose] public section
noncomputable section
namespace CatLib.TraceFourier
open Finset WeightedLp Real
open scoped Classical
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 700000
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ} (T : TraceFourier t u)
    {x : A} (n : x ≠ 0) {a : ℝ}
local notation "D" => T.source.expansion x
local notation "E" => T.target.expansion (T.transform x)
local notation "p" => T.source.schatten
local notation "q" => T.target.schatten
local notation "Y" => T.transform x
local notation "N" => T.source.schatten (1/2) x

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
theorem nonzero (n : x ≠ 0) : Y ≠ 0 := (map_ne_zero_iff _ T.transform.injective).mpr n

theorem curve_value (ha : 0 < a) (hb : 0 < 1-a) :
    T.curve (D).frame (E).frame (T.source.spectralDistribution ha n)
      (T.target.spectralDistribution hb (T.nonzero n)) ((2*a-1:ℝ) : ℂ) =
      (q (1-a) Y : ℂ) / p a x := by
  let d := T.target.spectralDistribution hb (T.nonzero n)
  rw [curve,T.source.spectral_power]
  conv_lhs =>
    arg 5
    rw [show 2*a-1 = 1-2*(1-a) by ring,← one_smul ℂ (d.power _)]
  rw [T.form_smul,mul_one,T.form_target,T.target.spectral_dual hb (T.nonzero n),
    div_eq_mul_inv,mul_comm]

def entropyCurve (n : x ≠ 0) : ℂ → ℂ :=
  T.curve (D).frame (E).frame (T.source.squareDistribution n)
    (T.target.squareDistribution (T.nonzero n))

theorem entropyCurve_zero : T.entropyCurve n 0 = 1 := by
  have k := T.curve_value n (a := 1/2) (by norm_num) (by norm_num)
  simp only [show 2*((1:ℝ)/2)-1=0 by norm_num,Complex.ofReal_zero,
    show 1-(1:ℝ)/2=1/2 by norm_num,T.isometry,
    div_self (Complex.ofReal_ne_zero.mpr (T.source.schatten_pos _ n).ne')] at k
  exact k

theorem entropyCurve_deriv :
    HasDerivAt (T.entropyCurve n)
      (Complex.ofReal ((-4*N^2*log N - (T.source.entropy x + T.target.entropy Y)) / (2*N^2))) 0 := by
  let d := T.source.squareDistribution n
  let e := T.target.squareDistribution (T.nonzero n)
  have k := T.curve_deriv (D).frame (E).frame d e
  rw [T.target.square_power (T.nonzero n),T.source.square_power n] at k
  have a := T.form_smul (D).frame (E).frame 1 (↑(q (1/2) Y))⁻¹ d.tangent (E).coeff
  have b := T.form_smul (D).frame (E).frame (↑N)⁻¹ 1 (D).coeff e.tangent
  rw [one_smul,one_mul,T.form_source,T.source.square_tangent n] at a
  rw [one_smul,mul_one,T.form_target,T.target.square_tangent (T.nonzero n)] at b
  rw [a,b,T.isometry] at k
  convert k using 1 <;> try rfl
  push_cast
  ring

end CatLib.TraceFourier
