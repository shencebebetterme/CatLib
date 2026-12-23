/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:45:18 +08:00
-/
module

public import CatLib.GroupTheory.IndicatorPowers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

/-! # Integer power factors of the cyclic carry cocycle

Schauenburg, Proposition 5.2. The calculation telescopes before taking
the order of the image of a degree. -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.Cyclic
variable {N : ℕ} [NeZero N] {A : Type*} [CommGroup A]

abbrev C (N : ℕ) := Multiplicative (ZMod N)
def rep (x : C N) : ℤ := x.toAdd.val

omit [NeZero N] in
@[simp] theorem rep_one : rep (1 : C N) = 0 := by simp [rep]

def carry (x y : C N) : ℤ := rep x + rep y - rep (x*y)

theorem carry_dvd (x y : C N) : (N : ℤ) ∣ carry x y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [carry, rep]

/-- Equation (5.7), using a root of order dividing N². -/
def kappa (ρ : A) (x y z : C N) : A := ρ ^ (carry x y * rep z)

theorem cocycle {ρ : A} (e : ρ ^ ((N : ℤ)*N) = 1) :
    IsAssociatorCocycle (kappa (N := N) ρ) := by
  intro x y z t
  simp only [kappa, ← zpow_add]
  rw [← mul_inv_eq_one, ← zpow_sub]
  have eq : carry (x*y) z * rep t + carry x y * rep (z*t) -
      (carry x y * rep z + carry x (y*z) * rep t + carry y z * rep t) =
      -(carry x y * carry z t) := by simp only [carry, mul_assoc]; ring
  obtain ⟨a,ha⟩ := carry_dvd x y
  obtain ⟨b,hb⟩ := carry_dvd z t
  rw [eq, ha, hb, show -((N : ℤ)*a*(N*b)) = (N*N : ℤ)*-(a*b) by ring, zpow_mul, e, one_zpow]

omit [NeZero N] in
theorem normalized (ρ : A) : IsNormalizedAssociator (kappa (N := N) ρ) := by
  constructor <;> intros <;> simp [kappa, carry]

omit [NeZero N] in
/-- Telescoping for all integer powers, including negative powers. -/
theorem factor_kappa (ρ : A) (x : C N) (m : ℤ) :
    factor (kappa ρ) x m = ρ ^ ((m * rep x - rep (x^m)) * rep x) := by
  refine recurrence (g := fun i => ρ ^ ((i * rep x - rep (x^i)) * rep x)) (by simp) ?_ m
  intro i
  rw [factor_succ, mul_div_cancel_left, kappa, div_eq_mul_inv, ← zpow_sub, add_comm i 1, zpow_add, zpow_one, carry]
  congr 1
  ring

theorem order (x : C N) : orderOf x = N / Nat.gcd N x.toAdd.val := by
  have e : (Multiplicative.ofAdd (1 : ZMod N)) ^ x.toAdd.val = x := by
    apply Multiplicative.toAdd.injective
    simp
  conv_lhs => rw [← e]
  rw [orderOf_pow, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

def exponent (x : C N) : ℤ := ((x.toAdd.val / Nat.gcd N x.toAdd.val : ℕ) : ℤ) * rep x

theorem order_rep (x : C N) :
    (orderOf x : ℤ) * rep x = (N : ℤ) * (x.toAdd.val / Nat.gcd N x.toAdd.val : ℕ) := by
  rw [order, rep]
  norm_cast
  have hp : 0 < Nat.gcd N x.toAdd.val := Nat.gcd_pos_of_pos_left _ (NeZero.pos _)
  apply Nat.mul_right_cancel hp
  rw [mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

theorem factor_period (ρ : A) (x : C N) (s : ℤ) :
    factor (kappa ρ) x (s * orderOf x) = (ρ ^ N) ^ (s * exponent x) := by
  rw [factor_kappa, mul_comm s (orderOf x : ℤ), zpow_mul x, zpow_natCast, pow_orderOf_eq_one,
    one_zpow, rep_one, sub_zero, ← zpow_natCast, ← zpow_mul, exponent]
  congr 1
  rw [mul_right_comm (orderOf x : ℤ), order_rep]
  ring

/-- The standard root used in (5.7). -/
def root (N : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (↑(N*N : ℕ) : ℂ))) (Complex.exp_ne_zero _)

theorem primitive : IsPrimitiveRoot (root N) (N*N) :=
  IsPrimitiveRoot.coe_units_iff.mp (Complex.isPrimitiveRoot_exp (N*N) (NeZero.ne _))

/-- Negative t accounts for CatLib's convention for the associator. -/
def twist (N : ℕ) (t : ℤ) : C N → C N → C N → ℂˣ := kappa (root N ^ (-t))

theorem twist_cocycle (t : ℤ) : IsAssociatorCocycle (twist N t) := by
  apply cocycle
  rw [← zpow_mul, mul_comm, zpow_mul, ← Nat.cast_mul, zpow_natCast, primitive.pow_eq_one, one_zpow]

theorem twist_factor (x : C N) (s t : ℤ) :
    (factor (twist N t) x (-(s * orderOf x)))⁻¹ =
      (root N ^ N) ^ (-(s*t*exponent x)) := by
  rw [twist, ← neg_mul, factor_period, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    ← zpow_neg, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

theorem root_pow :
    ((root N ^ N : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / N) := by
  rw [Units.val_pow_eq_pow_val, root, Units.val_mk0, ← Complex.exp_nat_mul, Nat.cast_mul]
  congr 1
  have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

/-- The first multiplier in (5.8) differs from the actual power factor.
Take k = 2 mod 5 and s = t = 1. -/
theorem printed_multiplier_failure :
    let x : C 5 := Multiplicative.ofAdd 2
    kappa (root 5) x x⁻¹ x ≠ (factor (twist 5 1) x (-(1 * orderOf x : ℤ)))⁻¹ := by
  intro x
  rw [twist_factor, kappa, ← zpow_natCast, ← zpow_mul, Ne, ← mul_inv_eq_one, ← zpow_sub,
    primitive.zpow_eq_one_iff_dvd]
  decide

end CatLib.GroupIndicator.Cyclic
