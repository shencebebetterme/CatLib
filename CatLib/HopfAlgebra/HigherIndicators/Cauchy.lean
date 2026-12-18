/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:10:10 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Arithmetic
public import CatLib.HopfAlgebra.Exponent.Naturality
public import CatLib.GroupTheory.AssociatorSpecialization

/-! # Cauchy's theorem for semisimple Hopf algebras -/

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

section
variable [FiniteDimensional k V] [IsAlgClosed k]

theorem coprime_value {a : ℕ} (c : a.Coprime (d)) : (ν) a = (ν) 1 := by
  have : NeZero (orderOf (t)) := ⟨exponent_ne_zero k π⟩
  let r := finrank k (invariants k π (Module.finBasis k V) 1)
  have e : (ν) 1 = (r : k) := by
    rw [show (r : k) = _ from multiplicity k π (Module.finBasis k V) 1,pow_one]
    rw [indicator,HopfIndicator.power,pow_one]
    rfl
  have eq : LinearMap.trace k _ (t) = ((N) * r : ℕ) := by
    simpa only [pow_one,e,Nat.cast_mul] using second k π 1
  have h := PeriodicTrace.rational_power (t) (pow_orderOf_eq_one _) c eq
  rw [second,Nat.cast_mul,← e] at h
  exact mul_left_cancel₀ (dim_ne_zero k H) h

end

variable (H)
local notation "ρ" => Algebra.lmul k H
local notation "χ" => regularCharacter k H

omit [CharZero k] [IsSemisimpleRing H] in
theorem regular_power (m : ℕ) :
    (χ) ^ (m+1) = ((N) : k)^m • (χ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,ih,smul_mul_assoc,← sq,regularCharacter_sq,smul_smul,pow_succ]

variable (a : Basis ι k H)

omit [CharZero k] in
theorem regular_multiplicity (m : ℕ) :
    (finrank k (invariants k (ρ) a (m+1)) : k) = ((N) : k)^m := by
  rw [multiplicity]
  change ((χ) ^ (m+1)).ofConv (I₀) = _
  rw [regular_power]
  change ((N) : k)^m * (χ).ofConv (I₀) = _
  rw [regular_integral,mul_one]

theorem cauchy_split [IsAlgClosed k] {p : ℕ} (hp : p.Prime) (hd : p ∣ (N)) :
    p ∣ HopfExponent.exponent k H := by
  by_contra h
  have : NeZero p := ⟨hp.ne_zero⟩
  let b₀ := Module.finBasis k H
  let U := invariants k (ρ) b₀ p
  have e : indicator k (ρ) p = 1 := by
    rw [coprime_value k (ρ) (by rw [regular_exponent]; exact hp.coprime_iff_not_dvd.mpr h),
      indicator,HopfIndicator.power,pow_one]
    exact regular_integral k H
  have mult : finrank k U = (N)^(p-1) := by
    apply Nat.cast_injective (R := k)
    rw [Nat.cast_pow,← regular_multiplicity k H b₀,Nat.sub_add_cancel hp.pos]
  have div : p ∣ finrank k U := mult.symm ▸ dvd_pow hd (by have := hp.two_le; omega)
  obtain ⟨K,field,alg,ch,⟨f⟩⟩ := exists_algebraicInteger_reduction k hp
  obtain ⟨x,hx,red⟩ := prime_order_trace_reduction hp _ (rotation_period k (ρ) b₀ p) f
  rw [first,e] at hx
  have one : x = 1 := Subtype.ext hx
  change f x = (finrank k U : K) at red
  rw [one,map_one,(CharP.cast_eq_zero_iff K p _).mpr div] at red
  exact one_ne_zero red

/-- KSZ §3.4 over arbitrary characteristic-zero fields. -/
theorem cauchy {p : ℕ} (hp : p.Prime) (hd : p ∣ (N)) :
    p ∣ HopfExponent.exponent k H := by
  let K := AlgebraicClosure k
  have : IsSemisimpleRing (K ⊗[k] H) := isSemisimpleRing_baseChange k K H
  rw [← HopfExponent.baseChange k H K]
  exact cauchy_split K _ hp (by rw [Module.finrank_baseChange]; exact hd)

theorem prime_dvd_iff {p : ℕ} (hp : p.Prime) :
    p ∣ HopfExponent.exponent k H ↔ p ∣ (N) := by
  have h := (HopfExponent.period_iff k H (antipode_sq_eq_one k H) _).mp
    (HopfExponent.cubic_charZero k H)
  exact ⟨fun a => hp.dvd_of_dvd_pow (a.trans h), cauchy k H hp⟩

end CatLib.HigherIndicator
