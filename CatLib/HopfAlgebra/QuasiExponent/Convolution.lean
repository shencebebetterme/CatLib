/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:43:16 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Antipode

/-! # Twisted powers over a full antipode period -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

local notation "S" => antipode k (A := H)
set_option maxHeartbeats 800000

theorem power_add (n m : ℕ) :
    power k H (n+m) = power k H n * ((shift k H)^n).convPostcomp (power k H m) := by
  induction n with
  | zero => rw [zero_add,power,one_mul,pow_zero]; rfl
  | succ n ih =>
    rw [Nat.succ_add,power,ih,power]
    let f := (shift k H).convPostcomp (C := H)
    change toConv LinearMap.id * f (power k H n * ((shift k H)^n).convPostcomp (power k H m)) =
      toConv LinearMap.id * f (power k H n) * _
    rw [map_mul,mul_assoc,pow_succ' (shift k H)]
    rfl

theorem shift_cancel (n : ℕ) (x : H) : (((S)^2)^n) (((shift k H)^n) x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ ((S)^2),pow_succ' (shift k H),Module.End.mul_apply]
    have e (y : H) : ((S)^2) (shift k H y) = y := by
      change (S) ((S) (shift k H y)) = y
      simp [shift_apply]
    exact (congrArg (fun z => (((S)^2)^n) z) (e (((shift k H)^n) x))).trans (ih x)

variable {k H} in
theorem shift_formula {n : ℕ} (hn : 0 < n) (e : orderOf ((S)^2) ∣ n) :
    (shift k H).toLinearMap = ((S)^2)^(n-1) := by
  ext x
  have h := shift_cancel k H 1 x
  rw [pow_one,pow_one] at h
  have t := congrArg (fun z : H => (((S)^2)^(n-1)) z) h
  rw [← Module.End.mul_apply,← pow_succ,Nat.sub_add_cancel hn,
    orderOf_dvd_iff_pow_eq_one.mp e,Module.End.one_apply] at t
  exact t

variable {n : ℕ} (d : orderOf ((antipode k (A := H))^2) ∣ n)
include d

theorem power_period (j : ℕ) : power k H (n*j) = power k H n ^ j := by
  have eq : (shift k H)^n = AlgHom.id k H := by
    ext x
    have e := shift_cancel k H n x
    rw [orderOf_dvd_iff_pow_eq_one.mp d,Module.End.one_apply] at e
    exact e
  induction j with
  | zero => rw [mul_zero,power,pow_zero]
  | succ j ih =>
    rw [Nat.mul_succ,add_comm,power_add,eq,ih,pow_succ' (power k H n)]
    rfl

theorem difference_period (m j : ℕ) :
    difference k H n m (n*j) = ((power k H n - 1)^m * power k H n ^ j).ofConv := by
  induction m generalizing j with
  | zero => rw [difference_zero,power_period k H d,pow_zero,one_mul]
  | succ m ih =>
    rw [difference_succ]
    rw [show n+n*j = n*(j+1) by ring,ih,ih,pow_succ (power k H n - 1),
      mul_assoc,sub_mul,one_mul,← pow_succ',mul_sub,ofConv_sub]

theorem difference_period_iff (m : ℕ) :
    difference k H n m 0 = 0 ↔ (power k H n - 1)^m = 0 := by
  have h := difference_period k H d m 0
  rw [mul_zero,pow_zero,mul_one] at h
  rw [h]
  exact WithConv.ofConv_injective.eq_iff

omit d in
theorem convolution_test [CharZero k] (n : ℕ) :
    qexp k H ∣ n ↔ orderOf ((S)^2) ∣ n ∧ IsNilpotent (power k H n - 1) := by
  constructor
  · intro h
    have a := (square_order k H).trans h
    obtain ⟨m,hm⟩ := (difference_test k H _).mp h
    exact ⟨a,m,(difference_period_iff k H a m).mp hm⟩
  · rintro ⟨a,m,h⟩
    exact (difference_test k H _).mpr ⟨m,(difference_period_iff k H a m).mpr h⟩

end CatLib.QuasiExponent
