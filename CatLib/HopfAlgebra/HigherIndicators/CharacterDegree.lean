/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:14:36 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Order
public import Mathlib.RingTheory.PowerBasis

/-! # The degree bound for module order -/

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

open Polynomial
local notation "χ" => character k π

variable (H) in
/-- The character space of H, spanned by traces of finite matrix representations. -/
def characterSpace : Submodule k (D) := Submodule.span k
  {f | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : H →ₐ[k] Matrix ι ι k),
    ∀ x : H, f.ofConv x = (ρ x).trace}

variable [FiniteDimensional k V]

omit [CharZero k] [IsSemisimpleRing H] in
theorem power_mem (m : ℕ) : (χ) ^ m ∈ characterSpace k H := by
  let a := Module.finBasis k V
  apply Submodule.subset_span
  refine ⟨Fin m → Fin (finrank k V),inferInstance,inferInstance,tensorRep k π a m,?_⟩
  intro x
  rw [character_eq k π a,← sum_diagonal]
  simp only [Matrix.trace,Matrix.diag_apply,tensorRep_apply,WithConv.ofConv_sum,LinearMap.sum_apply]

omit [CharZero k] [IsSemisimpleRing H] in
theorem degree_le :
    (minpoly k (χ)).natDegree ≤ finrank k (characterSpace k H) := by
  let f : Fin (minpoly k (χ)).natDegree → characterSpace k H :=
    fun i => ⟨(χ)^i.val,power_mem k π _⟩
  have h : LinearIndependent k f :=
    LinearIndependent.of_comp (characterSpace k H).subtype (linearIndependent_pow (K := k) (χ))
  simpa using h.fintype_card_le_finrank

variable [Nontrivial V]
local notation "o" => moduleOrder k π

/-- The sharper estimate following Corollary 5.1. If the degree were
smaller than the order, shifting the minimal polynomial relation up to
the order and integrating would kill every term except the leading one. -/
theorem order_le_degree : (o) ≤ (minpoly k (χ)).natDegree := by
  let p := minpoly k (χ)
  by_contra! h
  let n := (o) - p.natDegree
  have e : n + p.natDegree = (o) := Nat.sub_add_cancel h.le
  have z : (χ)^n * aeval (χ) p = 0 := by rw [minpoly.aeval,mul_zero]
  rw [aeval_eq_sum_range,Finset.sum_range_succ,mul_add,Finset.mul_sum] at z
  have h₀ := DFunLike.congr_fun (congrArg WithConv.ofConv z) (I₀)
  simp only [mul_smul_comm,← pow_add,ofConv_add,LinearMap.add_apply,ofConv_sum,
    LinearMap.sum_apply,ofConv_smul,LinearMap.smul_apply,← mult_cast,e,ofConv_zero,
    LinearMap.zero_apply] at h₀
  rw [Finset.sum_eq_zero,zero_add] at h₀
  · have mon : p.coeff p.natDegree = 1 :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral (R := k) (χ))).coeff_natDegree
    rw [mon,one_smul] at h₀
    exact Nat.cast_ne_zero.mpr (order_spec k π).2.ne' h₀
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have lo : n + i < (o) := by omega
    have a : 0 < n := Nat.sub_pos_of_lt h
    have r : mult k π (n+i) = 0 := Nat.eq_zero_of_not_pos fun hr =>
      lo.not_ge (order_le k π (by omega) hr)
    rw [r,Nat.cast_zero,smul_zero]

theorem order_le_characterSpace : (o) ≤ finrank k (characterSpace k H) :=
  (order_le_degree k π).trans (degree_le k π)

end CatLib.HigherIndicator
