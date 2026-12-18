/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:12:27 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Cauchy
public import CatLib.NumberTheory.FirstTrace
public import CatLib.FusionRing.Grading.PrimePower

/-! # The order of a module and its tensor multiplicity -/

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

variable [FiniteDimensional k V]
open scoped Classical

def mult (n : ℕ) := finrank k (invariants k π (Module.finBasis k V) n)

local notation "r" => mult k π
local notation "χ" => character k π
local notation "B" => (L) (χ)

omit [CharZero k] in
theorem mult_cast (n : ℕ) : ((r) n : k) = ((χ)^n).ofConv (I₀) :=
  multiplicity k π _ n

theorem mult_eq (n : ℕ) : (r) n = finrank k (invariants k π b n) := by
  apply Nat.cast_injective (R := k)
  rw [mult_cast,multiplicity]

theorem character_moment (n : ℕ) :
    LinearMap.trace k (D) ((B)^n) = (((N) * (r) n : ℕ) : k) := by
  rw [← map_pow,Nat.cast_mul,mult_cast]
  exact dual_trace k H _

variable [Nontrivial V]

theorem exponent_mult : 0 < (r) (d) := by
  let a := Module.finBasis k V
  have : NeZero (d) := ⟨exponent_ne_zero k π⟩
  have h : (ν) (d) = (finrank k V : k) := by
    simpa only [zero_add,at_zero] using periodic k π 0
  rw [← first k π a] at h
  by_contra! z
  have u : Subsingleton (invariants k π a (d)) := not_nontrivial_iff_subsingleton.mp
    fun _ => z.not_gt (show 0 < finrank k (invariants k π a (d)) from finrank_pos)
  have e : rotation k π a (d) = 0 := LinearMap.ext fun x => u.elim _ _
  rw [e,map_zero] at h
  exact Nat.cast_ne_zero.mpr (show 0 < finrank k V from finrank_pos).ne' h.symm

theorem exists_order : ∃ n, 0 < n ∧ 0 < (r) n :=
  ⟨(d),Nat.pos_of_ne_zero (exponent_ne_zero k π),exponent_mult k π⟩

def moduleOrder : ℕ := Nat.find (exists_order k π)
local notation "o" => moduleOrder k π

theorem order_spec : 0 < (o) ∧ 0 < (r) (o) := Nat.find_spec (exists_order k π)

theorem order_le {n : ℕ} (hn : 0 < n) (hr : 0 < (r) n) : (o) ≤ n :=
  Nat.find_min' (exists_order k π) ⟨hn,hr⟩

theorem order_le_exponent : (o) ≤ (d) :=
  order_le k π (Nat.pos_of_ne_zero (exponent_ne_zero k π)) (exponent_mult k π)

/-- KSZ Theorem 4.2. The first nonzero invariant space in positive
degree need not have dimension one. -/
theorem order_bounds [IsAlgClosed k] :
    (o) ≤ (N) ∧ (o) ∣ (N) * (r) (o) := by
  obtain ⟨pos,nz⟩ := order_spec k π
  have lo (n : ℕ) (hn : 0 < n) (lt : n < (o)) :
      LinearMap.trace k (D) ((B)^n) = 0 := by
    have e : (r) n = 0 := Nat.eq_zero_of_not_pos fun h => lt.not_ge (order_le k π hn h)
    rw [character_moment,e,mul_zero,Nat.cast_zero]
  have ne : LinearMap.trace k (D) ((B)^(o)) ≠ 0 := by
    rw [character_moment,Nat.cast_mul]
    exact mul_ne_zero (dim_ne_zero k H) (Nat.cast_ne_zero.mpr nz.ne')
  have int (n : ℕ) (_ : 0 < n) : IsIntegral ℤ (LinearMap.trace k (D) ((B)^n)) := by
    rw [character_moment]
    exact isIntegral_natCast _
  obtain ⟨le,hi⟩ := Frobenius.first_trace (B) int pos lo ne
  rw [(WithConv.linearEquiv k (Module.Dual k H)).finrank_eq,Subspace.dual_finrank_eq] at le
  rw [character_moment] at hi
  exact ⟨le,dvd_of_integral_natCast_div pos.ne' hi⟩

end CatLib.HigherIndicator
