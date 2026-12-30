/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:47:54 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FrobeniusQuotient
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningTorus
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningHighest

/-! # Cartan generators of the primitive quotient

The toral Pascal identity gives the translation law at the period, even
for negative shifts. Its increment is one. The projected straightening
identity then recovers the Cartan commutators.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι)
    {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
local notation "π" => reduce D 1
local notation "Q" => Reduced D 1

include odd hl hp

theorem reduce_lie_pos_neg (i : ι) {t : ℕ} (ht : 0 < t) (htl : t ≤ l) :
    ⁅π (dp D .pos i t), π (dp D .neg i t)⁆ = π (toralBinomial D i 0 t) := by
  rw [Ring.lie_def, ← map_mul, dp_straightening, min_self, map_sum,
    sum_eq_add 0 t (by omega)]
  · rw [Nat.sub_self, dp_zero, dp_zero, one_mul, mul_one, toralBinomial_zero, mul_one,
      Nat.sub_zero, map_mul, show 2*(t:ℤ)-t-t = 0 by omega, add_sub_cancel_left]
  · intro a ha hn
    rw [mem_range] at ha
    rw [map_mul, reduce_one_dp_lt D odd hl hp .pos i (by omega) (by omega), mul_zero]
  · exact fun e => (e (mem_range.mpr (Nat.succ_pos _))).elim
  · exact fun e => (e (mem_range.mpr (Nat.lt_succ_self _))).elim

variable (i : ι)
local notation "T" => fun c t => π (toralBinomial D i c t)
local notation "q" => D.param i

omit odd hl hp in
private theorem toral_step (c : ℤ) (t : ℕ) :
    (T) (c+1) (t+1) =
      weight q (t+1) • (T) c (t+1) + weight q (t-c) • (T) c t := by
  dsimp only
  rw [toralBinomial_step, map_add, map_smul, map_smul, map_mul, reduce_one_torusInv, one_mul]

private theorem toral_nat (n t : ℕ) (ht : t ≤ l) :
    (T) n t = quantumChoose q⁻¹ n t • (1 : Q) + if t = l then (T) 0 l else 0 := by
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero]
    by_cases h : t = l
    · subst t
      rw [ite_eq_left rfl, quantumChoose_eq_zero _ (by omega), zero_smul, zero_add]
    rw [ite_eq_right h, add_zero]
    by_cases e : t = 0
    · subst t; simp
    dsimp only
    rw [← reduce_lie_pos_neg D odd hl hp i (by omega) ht,
      reduce_one_dp_lt D odd hl hp .pos i (by omega) (by omega),
      quantumChoose_eq_zero _ (by omega), zero_smul, zero_lie]
  | succ n ih =>
    cases t with
    | zero => simp [show 0 ≠ l by omega]
    | succ t =>
      rw [Nat.cast_succ, toral_step, ih _ ht, ih _ (by omega), ite_eq_right (show t ≠ l by omega),
        add_zero, quantumChoose_succ, weight_inv, neg_neg, weight_inv, neg_sub,
        add_smul, mul_smul, mul_smul, smul_add, add_right_comm]
      by_cases e : t+1 = l
      · have hw : weight q (t+1) = 1 := by
          rw [← Nat.cast_succ, show t.succ = l from e, weight, zpow_natCast, (hp i).pow_eq_one,
            Units.val_one]
        rw [hw, one_smul, one_smul]
      · simp [e]

private theorem toral_translate (c : ℤ) (t : ℕ) (ht : t ≤ l) :
    (T) (c+l) t = (T) c t + if t = l then 1 else 0 := by
  induction t generalizing c with
  | zero => simp [show 0 ≠ l by omega]
  | succ t ih =>
    have h₀ : (T) (0+l) (t+1) = (T) 0 (t+1) + if t+1 = l then 1 else 0 := by
      rw [zero_add, toral_nat D odd hl hp i l _ ht]
      have z := toral_nat D odd hl hp i 0 _ ht
      rw [Nat.cast_zero, quantumChoose_eq_zero _ (Nat.succ_pos _), zero_smul, zero_add] at z
      rw [z, add_comm]
      by_cases e : t+1 = l
      · rw [ite_eq_left e, e, quantumChoose_self, one_smul, ite_eq_left rfl]
      · rw [ite_eq_right e, quantumChoose_order (hp i).inv odd hl (Nat.succ_pos t) (by omega),
          zero_smul, ite_eq_right e]
    have step (a : ℤ) :
        ((T) (a+1+l) (t+1) = (T) (a+1) (t+1) + if t+1 = l then 1 else 0) ↔
        ((T) (a+l) (t+1) = (T) a (t+1) + if t+1 = l then 1 else 0) := by
      have w : weight q (t-(a+l)) = weight q (t-a) := by
        rw [← sub_sub, sub_eq_add_neg _ (l : ℤ), weight_add, weight_eq q (-(l : ℤ)),
          zpow_neg, zpow_natCast, (IsPrimitiveRoot.coe_units_iff.mpr (hp i)).pow_eq_one, inv_one, mul_one]
      have u : weight q (t+1) • (if t+1 = l then 1 else (0 : Q)) =
          (if t+1 = l then 1 else (0 : Q)) := by
        split
        · next e =>
          rw [← Nat.cast_succ, show t.succ = l from e, weight, zpow_natCast, (hp i).pow_eq_one,
            Units.val_one, one_smul]
        · rw [smul_zero]
      rw [add_right_comm a, toral_step, toral_step, ih _ (by omega),
        ite_eq_right (show t ≠ l by omega), add_zero, w, add_right_comm (_ • (T) a (t+1)),
        add_left_inj]
      exact ⟨fun e => smul_right_injective _ (show weight q (t+1) ≠ 0 from Units.ne_zero _)
        (by dsimp only at e ⊢; rw [e, smul_add, u]), fun e => by rw [e, smul_add, u]⟩
    induction c with
    | zero => exact h₀
    | succ a ha => exact (step _).mpr ha
    | pred a ha => exact (step _).mp (by rw [sub_add_cancel]; exact ha)

theorem reduce_toral_multiple (a : ℤ) :
    (T) (l*a) l = (T) 0 l + a • (1 : Q) := by
  have h (c : ℤ) : (T) (c+l) l = (T) c l + 1 := by
    simpa using toral_translate D odd hl hp i c l le_rfl
  induction a with
  | zero => simp
  | succ a ha =>
    rw [mul_add, mul_one, h, ha, add_smul, one_smul, add_assoc]
  | pred a ha =>
    rw [mul_sub, mul_one]
    have e := h ((l : ℤ) * -(a : ℤ) - l)
    rw [sub_add_cancel, ha] at e
    rw [eq_sub_of_add_eq e.symm, sub_smul, one_smul, add_sub_assoc]

theorem reduce_lie_toral (s : Half) (j : ι) :
    ⁅π (toralBinomial D i 0 l), π (dp D s j l)⁆ =
      (match s with | .pos => D.A i j | .neg => -D.A i j) • π (dp D s j l) := by
  rw [Ring.lie_def, ← map_mul, toralBinomial_mul_dp, zero_add, displacement.eq_def, map_mul]
  have h := reduce_toral_multiple D odd hl hp i
  dsimp only at h
  rw [h, mul_add, add_sub_cancel_left, mul_smul_comm, mul_one]
  rfl

end CatLib.QuantumGroup.Lusztig
