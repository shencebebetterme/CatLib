/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:07:09 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Convolution
public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual

/-! # Transposition of twisted Sweedler powers and quasi-exponents -/

public section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)

local instance finiteDualSpace : FiniteDimensional k (D) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm

theorem transpose_shift (f : D) (x : H) :
    (shift k (D) f).ofConv x = f.ofConv (shift k H x) := by
  have e := congrArg (fun y : D => y.ofConv (shift k H x)) (shift_cancel k (D) 1 f)
  change (shift k (D) f).ofConv (antipode k (antipode k (shift k H x))) = _ at e
  simpa [shift_apply] using e

theorem transpose_shift_pow (n : ℕ) (f : D) (x : H) :
    (((shift k (D))^n) f).ofConv x = f.ofConv (((shift k H)^n) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (shift k (D)), pow_succ (shift k H)]
    exact (transpose_shift k H _ _).trans (ih _)

/-- Expanding the power from its other end avoids commuting S⁻² with
an entire twisted power when passing to the dual. -/
theorem power_last (n : ℕ) {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) :
    (power k H (n+1)).ofConv x =
      ∑ i ∈ r.index, (power k H n).ofConv (r.left i) * ((shift k H)^n) (r.right i) := by
  rw [power_add, power_one, r.convMul_apply]
  rfl

theorem transpose_power (n : ℕ) (f : D) (x : H) :
    ((power k (D) n).ofConv f).ofConv x = f.ofConv ((power k H n).ofConv x) := by
  induction n generalizing f x with
  | zero =>
    rw [power_zero, power_zero, map_smul, ofConv_smul, LinearMap.smul_apply]
    change f.ofConv 1 * counit (R := k) x = counit (R := k) x * f.ofConv 1
    exact mul_comm _ _
  | succ n ih =>
    let r := ℛ k x
    let s := ℛ k f
    rw [power_last k (D) n s, power_last k H n r, map_sum, ofConv_sum, LinearMap.sum_apply]
    simp only [r.convMul_apply, ih, transpose_shift_pow]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← bidual_apply, bidual_mul, s.convMul_apply]
    rfl

theorem transpose_difference (n m j : ℕ) (f : D) (x : H) :
    (difference k (D) n m j f).ofConv x = f.ofConv (difference k H n m j x) := by
  induction m generalizing j with
  | zero => rw [difference_zero, difference_zero, transpose_power]
  | succ m ih =>
    rw [difference_succ, difference_succ, LinearMap.sub_apply, LinearMap.sub_apply,
      ofConv_sub, LinearMap.sub_apply, map_sub, ih, ih]

theorem transpose_zero (n m j : ℕ) :
    difference k (D) n m j = 0 ↔ difference k H n m j = 0 := by
  constructor
  · intro e
    refine LinearMap.ext fun x => (bidual k H).injective (WithConv.ext (LinearMap.ext fun f => ?_))
    rw [bidual_apply, ← transpose_difference, e]
    simp
  · intro e
    refine LinearMap.ext fun f => WithConv.ext (LinearMap.ext fun x => ?_)
    rw [transpose_difference, e]
    simp

/-- Etingof–Gelaki Proposition 2.5(3). -/
theorem dual [CharZero k] : qexp k (D) = qexp k H := by
  apply Nat.dvd_antisymm
  · rw [difference_test]
    simp_rw [transpose_zero]
    exact (difference_test k H _).mp dvd_rfl
  · rw [difference_test]
    simp_rw [← transpose_zero k H]
    exact (difference_test k (D) _).mp dvd_rfl

end CatLib.QuasiExponent
