/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:51:08 +08:00
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Tactic

/-! # The formal coordinate flow of t²∂ₜ -/

@[expose] public section
namespace CatLib.ConformalBlocks

open PowerSeries

/-- The formal coordinate t/(1−at). Its linear coefficient is one. -/
noncomputable def quadraticCoordinateFlow (a : ℂ) : PowerSeries ℂ :=
  X * mk (fun n ↦ a^n)

theorem quadraticCoordinateFlow_coeff (a : ℂ) (n : ℕ) :
    coeff (n+1) (quadraticCoordinateFlow a) = a^n := by
  simp [quadraticCoordinateFlow, coeff_succ_X_mul]

private theorem flow_spec (a : ℂ) :
    quadraticCoordinateFlow a * (1 - C a * X) = X := by
  have h := congrArg (rescale a) (mk_one_mul_one_sub_eq_one ℂ)
  simp only [map_mul, map_sub, map_one, rescale_X, rescale_mk, Pi.one_apply, mul_one] at h
  simp only [quadraticCoordinateFlow, mul_assoc, h, mul_one]

/-- Composing the coordinate changes adds their times. This realizes one
additive one-parameter subgroup of the identity-first-jet group. -/
theorem quadraticCoordinateFlow_add (a b : ℂ) :
    (quadraticCoordinateFlow a).subst (quadraticCoordinateFlow b) = quadraticCoordinateFlow (a+b) := by
  let y := quadraticCoordinateFlow b
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' (by simp [y, quadraticCoordinateFlow])
  let f := substAlgHom (R:=ℂ) hy
  have hf : f X = y := substAlgHom_X hy
  have hc : f (C a) = C a := f.commutes a
  have ha := congrArg f (flow_spec a)
  simp only [map_mul, map_sub, map_one, hf, hc] at ha
  have hb : y * (1 - C b * X) = X := flow_spec b
  have he : f (quadraticCoordinateFlow a) * (1 - C (a+b) * X) = X := by
    calc
      _ = f (quadraticCoordinateFlow a) * (1 - C a * y) * (1 - C b * X) := by
        rw [map_add]
        linear_combination f (quadraticCoordinateFlow a) * C a * hb
      _ = X := by rw [ha, hb]
  rw [← coe_substAlgHom hy]
  change f (quadraticCoordinateFlow a) = quadraticCoordinateFlow (a+b)
  have hu : IsUnit (1 - C (a+b) * X : PowerSeries ℂ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  exact hu.mul_left_inj.mp (he.trans (flow_spec (a+b)).symm)

/-- The velocity at a=0 is t²: coefficientwise the derivative is one in
degree two and zero in every other degree. -/
theorem quadraticCoordinateFlow_generator (n : ℕ) :
    HasDerivAt (fun a : ℂ ↦ coeff n (quadraticCoordinateFlow a))
      (coeff n (X^2 : PowerSeries ℂ)) 0 := by
  cases n with
  | zero =>
    simpa [quadraticCoordinateFlow] using (hasDerivAt_const (0:ℂ) (0:ℂ))
  | succ n =>
    simp_rw [quadraticCoordinateFlow_coeff]
    convert hasDerivAt_pow n (0:ℂ) using 1
    rw [coeff_X_pow]
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ n => simp

/-- On a truncation on which the infinitesimal mode D is nilpotent,
its finite exponential integrates it to an additive one-parameter group
of invertible operators. -/
noncomputable def nilpotentModeFlow {A : Type*} [Ring A] [Algebra ℂ A] [Algebra ℚ A]
    (D : A) (hD : IsNilpotent D) : Multiplicative ℂ →* Aˣ where
  toFun a := (IsNilpotent.isUnit_exp (hD.smul a.toAdd)).unit
  map_one' := by apply Units.ext; simp
  map_mul' a b := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul]
    change IsNilpotent.exp ((a.toAdd + b.toAdd) • D) =
      IsNilpotent.exp (a.toAdd • D) * IsNilpotent.exp (b.toAdd • D)
    rw [add_smul]
    exact IsNilpotent.exp_add_of_commute (((Commute.refl D).smul_left a.toAdd).smul_right b.toAdd)
      (hD.smul a.toAdd) (hD.smul b.toAdd)

end CatLib.ConformalBlocks
