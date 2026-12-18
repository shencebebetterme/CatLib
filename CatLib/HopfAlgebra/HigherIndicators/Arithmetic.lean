/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:09:15 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Invariants
public import CatLib.NumberTheory.CoprimeTraces
public import Mathlib.Data.Nat.Squarefree

/-! # Integer values and Galois conjugacy of indicators -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra Coalgebra WithConv QuantumDouble IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "N" => finrank k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "S" => antipode k (A := H)
local notation "I₀" => integral k H
set_option maxHeartbeats 700000

variable {V : Type*} [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)
local notation "T" => Units.val (canonical k H)
local notation "L" => Algebra.lmul k (D)
local notation "P" => HopfIndicator.power k H
attribute [local instance] dualFinite

open Words
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V)
local notation "C" => coeff k π b
local notation "M" => LinearMap.toMatrixAlgEquiv b
attribute [local instance] dualHopfAlgebra

variable [CharZero k] [IsSemisimpleRing H]
local notation "A" => tensorRep k π b

local notation "d" => moduleExponent k π
local notation "t" => action k π
local notation "ν" => indicator k π

theorem exponent_ne_zero : (d) ≠ 0 := by
  have h := (HopfExponent.period_iff k H (antipode_sq_eq_one k H) _).mp
    (HopfExponent.cubic_charZero k H)
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.mp (dim_ne_zero k H)))
    ((moduleExponent_dvd k π).trans h)

variable [FiniteDimensional k V]

theorem periodic (m : ℕ) : (ν) (m + (d)) = (ν) m := by
  apply mul_left_cancel₀ (dim_ne_zero k H)
  rw [← second,← second,pow_add,moduleExponent,pow_orderOf_eq_one,mul_one]

theorem at_zero : (ν) 0 = (finrank k V : k) := by
  apply mul_left_cancel₀ (dim_ne_zero k H)
  rw [← second,pow_zero,Module.End.one_eq_id,LinearMap.trace_id,Module.finrank_tensorProduct,
    (WithConv.linearEquiv k (Module.Dual k H)).finrank_eq,Subspace.dual_finrank_eq,
    Nat.cast_mul,mul_comm]

variable [IsAlgClosed k]

/-- KSZ Corollary 3.2. The remaining period of the canonical operator
is coprime to the rotation period. -/
theorem integer_of_large (m : ℕ) (h : ((d) / Nat.gcd (d) m).Coprime m) :
    ∃ z : ℤ, (z : k) = (ν) m := by
  by_cases z : m = 0
  · exact ⟨finrank k V,by rw [z,at_zero]; simp⟩
  have : NeZero m := ⟨z⟩
  have e : orderOf ((t) ^ m) = (d) / Nat.gcd (d) m := orderOf_pow' _ z
  have : NeZero (orderOf ((t) ^ m)) :=
    ⟨ne_zero_of_dvd_ne_zero (exponent_ne_zero k π) (orderOf_pow_dvd _)⟩
  let a := Module.finBasis k V
  rw [← first k π a]
  exact PeriodicTrace.coprime _ (rotation_period k π a m) _ (pow_orderOf_eq_one ((t)^m))
    (e.symm ▸ h.symm) (dim_ne_zero k H) (by rw [first,second])

theorem integer_of_squarefree (h : Squarefree (d)) (m : ℕ) :
    ∃ z : ℤ, (z : k) = (ν) m := by
  apply integer_of_large
  by_cases e : m = 0
  · simp [e,Nat.div_self (Nat.pos_of_ne_zero (exponent_ne_zero k π))]
  exact Nat.coprime_div_gcd_of_squarefree h e

omit [FiniteDimensional k V] in
/-- The first Galois law of §3.3 in the winding presentation. -/
theorem galois_rotation {m : ℕ} [NeZero m] {ζ : k} (h : IsPrimitiveRoot ζ m)
    (σ : k ≃ₐ[ℚ] k) (a j : ℕ) (e : σ ζ = ζ ^ a) :
    σ (LinearMap.trace k _ (rotation k π b m ^ j)) =
    LinearMap.trace k _ (rotation k π b m ^ (j*a)) :=
  galois_finite_order_trace_pow _ (rotation_period k π b m) h σ a j e

/-- The second Galois law of §3.3. -/
theorem galois_indicator {ζ : k} (h : IsPrimitiveRoot ζ (d))
    (σ : k ≃ₐ[ℚ] k) (a m : ℕ) (e : σ ζ = ζ ^ a) :
    σ ((ν) m) = (ν) (m*a) := by
  have : NeZero (orderOf (t)) := ⟨exponent_ne_zero k π⟩
  have f := galois_finite_order_trace_pow (t) (pow_orderOf_eq_one _) h σ a m e
  rw [second,second,map_mul,map_natCast] at f
  exact mul_left_cancel₀ (dim_ne_zero k H) f

end CatLib.HigherIndicator
