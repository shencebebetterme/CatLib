/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:10:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.DenseTransports

/-! # Trace of geometric Frobenius on a three-point system

A degree-positive automorphism is a product of a geometric element and
a power of the chosen lift. The arithmetic group need not be supplied
with a representation in advance.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 980000

open IsLocalRing Module External.Companion Filter Topology
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
variable {p ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Finite k]
open Rational
variable {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (geometric k) V}
    {x : absolute k} {m : ℕ}

theorem geometric_normal (k : Type) [Field k] [Finite k] : (includeGeo k).range.Normal := by
  obtain ⟨d⟩ := degree k
  rw [← d.kernel]
  exact d.d.normal_ker

namespace ThreePointSystem
variable (A : ThreePointSystem ℓ p k V ρ)

/-- The absolute lift specified by the system. -/
def lift : absolute k := (Rational.lifted A.coord A.base).choose

theorem lift_eq : A.lift.toRingEquiv = A.β := (Rational.lifted A.coord A.base).choose_spec.1

theorem lift_const (m : ℕ) (z : Rational.const k) :
    (A.lift^m) z.val = z.val ^ ((Nat.card k)^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero,pow_one,AlgEquiv.one_apply]
  | succ m ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_pow,pow_succ',pow_mul]
    rw [show A.lift z.val = _ from (Rational.lifted A.coord A.base).choose_spec.2 z]

theorem decompose (h : ∀ z : Rational.const k, x z.val = z.val ^ ((Nat.card k)^m)) :
    ∃ g : geometric k, x = includeGeo k g * A.lift^m := by
  have t : (A.lift^m)⁻¹ * x ∈ (includeGeo k).range := by
    apply (Rational.image k _).mpr
    intro z
    rw [AlgEquiv.mul_apply,h,← A.lift_const,← AlgEquiv.mul_apply,inv_mul_cancel,AlgEquiv.one_apply]
  have a := (geometric_normal k).conj_mem _ t (A.lift^m)
  rw [mul_inv_cancel_left] at a
  obtain ⟨g,e⟩ := a
  exact ⟨g,by rw [e,inv_mul_cancel_right]⟩

def transport (g : geometric k) (m : ℕ) : (End (SeriesClosure ℓ) V)ˣ :=
  ρ.toHomUnits g * A.unit.unit ^ m

/-- The inverse of the degree-positive operator is geometric Frobenius. -/
def frobeniusTrace (g : geometric k) (m : ℕ) : SeriesClosure ℓ :=
  LinearMap.trace _ _ ((A.transport g m)⁻¹).val

theorem transports (g : geometric k) (m : ℕ) :
    Transports (includeGeo k) ρ (includeGeo k g * A.lift^m) (A.transport g m) := by
  have u : Transports (includeGeo k) ρ A.lift A.unit.unit := by
    intro x y v
    apply A.acts
    rw [← A.lift_eq]
    exact RingEquiv.ext fun t => DFunLike.congr_fun v t
  exact (Transports.geometric (includeGeo_injective k) ρ g).mul (geometric_normal k)
    (u.pow (geometric_normal k) (includeGeo_injective k) m)

theorem inverse_transport (g : geometric k) (m : ℕ) :
    Transports (includeGeo k) ρ (includeGeo k g * A.lift^m)⁻¹ (A.transport g m)⁻¹ := by
  intro x y e
  have h := A.transports g m y x (by rw [e]; group)
  apply (A.transport g m).isUnit.mul_left_cancel
  rw [← mul_assoc,Units.mul_inv,one_mul,← mul_assoc,h,mul_assoc,Units.mul_inv,mul_one]

theorem integral_det (g : geometric k) (m : ℕ) :
    IsIntegral (ZMod ℓ) (LinearMap.det ((A.transport g m)⁻¹).val) := by
  have h := constant_value (ZMod ℓ) A.det g⁻¹
  rw [transport,mul_inv_rev,← map_inv,← inv_pow,Units.val_mul,map_mul,Units.val_pow_eq_pow_val,
    map_pow,MonoidHom.coe_toHomUnits]
  have t : LinearMap.det (A.unit.unit⁻¹).val = 1 := by
    rw [← one_mul (LinearMap.det _),← A.normalized,← map_mul]
    change LinearMap.det (A.unit.unit.val * (A.unit.unit⁻¹).val) = LinearMap.det A.S
    rw [Units.mul_inv,map_one,A.normalized]
  rw [t,one_pow,one_mul]
  exact h

end ThreePointSystem

end CatLib.Frobenius.Deformation
