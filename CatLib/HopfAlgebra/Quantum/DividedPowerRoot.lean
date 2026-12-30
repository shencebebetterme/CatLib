/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:31:35 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerComparison
public import CatLib.HopfAlgebra.Quantum.QuantumOrder
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Divided powers at an odd root of unity

The first period of Pascal's triangle suffices to split every simple-root
divided power into its restricted part and a classical factorial power.
No division by a vanishing quantum factorial occurs.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false

variable {k ι : Type*} [Field k] {q : kˣ} {l : ℕ}
    (hq : IsPrimitiveRoot q l) (odd : Odd l) (hl : 1 < l)

include hq odd hl

private theorem oddParameter :
    (q : k) ≠ (q : k)⁻¹ ∧ orderOf ((q : k) ^ 2) = l := by
  have h := ((IsPrimitiveRoot.coe_units_iff.mpr hq).pow_of_coprime 2
    (Nat.coprime_two_left.mpr odd)).eq_orderOf.symm
  refine ⟨fun e => ?_, h⟩
  rw [sq, (mul_eq_one_iff_eq_inv₀ q.ne_zero).mpr e, orderOf_one] at h
  exact hl.ne h

theorem quantumInteger_ne_zero_of_lt_order {n : ℕ} (hn : 0 < n) (hnl : n < l) :
    quantumInteger k q n ≠ 0 := by
  obtain ⟨ha, he⟩ := oddParameter hq odd hl
  rw [Ne, quantumInteger_eq_zero_iff q ha, he]
  exact fun h => hnl.not_ge (Nat.le_of_dvd hn h)

theorem quantumFactorial_ne_zero_of_lt_order {n : ℕ} (hn : n < l) :
    quantumFactorial q n ≠ 0 := by
  obtain ⟨ha, he⟩ := oddParameter hq odd hl
  rw [Ne, quantumFactorial_eq_zero_iff q ha (by omega), he]
  exact hn.not_ge

omit odd hl in
theorem quantumFactorial_order (h : 0 < l) : quantumFactorial q l = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [quantumFactorial_succ, quantumInteger, zpow_neg, zpow_natCast,
    (IsPrimitiveRoot.coe_units_iff.mpr hq).pow_eq_one, inv_one, sub_self, zero_div, mul_zero]

theorem quantumChoose_order {r : ℕ} (hr : 0 < r) (hrl : r < l) :
    quantumChoose q l r = 0 := by
  have h := quantumChoose_mul_factorials q l r hrl.le
  rw [quantumFactorial_order hq (by omega)] at h
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero
    (quantumFactorial_ne_zero_of_lt_order hq odd hl hrl)
    (quantumFactorial_ne_zero_of_lt_order hq odd hl (by omega)))

/-- Translating the top index by one period leaves all lower columns
fixed and increments the last column by one. -/
theorem quantumChoose_add_order (n : ℕ) {r : ℕ} (hr : r ≤ l) :
    quantumChoose q (n+l) r = quantumChoose q n r + if r = l then 1 else 0 := by
  induction n generalizing r with
  | zero =>
    by_cases h : r = l
    · subst r
      simp [quantumChoose_eq_zero q (show 0 < l by omega)]
    by_cases h0 : r = 0
    · subst r
      simp [h]
    simp [h, quantumChoose_order hq odd hl (show 0 < r by omega) (by omega),
      quantumChoose_eq_zero q (show 0 < r by omega)]
  | succ n ih =>
    cases r with
    | zero => simp [show 0 ≠ l by omega]
    | succ r =>
      have h₁ : weight q ((↑(n+l : ℕ) : ℤ) - r) = weight q ((n : ℤ) - r) := by
        rw [Nat.cast_add, add_sub_right_comm, weight_add, weight_eq q l, zpow_natCast,
          (IsPrimitiveRoot.coe_units_iff.mpr hq).pow_eq_one, mul_one]
      rw [Nat.succ_add, quantumChoose_succ, quantumChoose_succ, ih hr, ih (by omega),
        ite_eq_right (show r ≠ l by omega), add_zero, h₁]
      split
      · next e =>
        have h₂ : weight q (-(r + 1 : ℤ)) = 1 := by
          rw [← Nat.cast_succ, show r.succ = l from e, weight_eq, zpow_neg, zpow_natCast,
            (IsPrimitiveRoot.coe_units_iff.mpr hq).pow_eq_one, inv_one]
        rw [h₂, one_mul, one_mul, add_right_comm]
      · simp

theorem quantumChoose_mul_order (m : ℕ) :
    quantumChoose q (m*l) l = (m : k) := by
  induction m with
  | zero => simp [quantumChoose_eq_zero q (show 0 < l by omega)]
  | succ m ih =>
    rw [Nat.succ_mul, quantumChoose_add_order hq odd hl _ le_rfl, ih, ite_eq_left rfl, Nat.cast_succ]

theorem quantumChoose_residue (m : ℕ) {r : ℕ} (hr : r < l) :
    quantumChoose q (r+m*l) r = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← add_assoc, quantumChoose_add_order hq odd hl _ hr.le, ih,
      ite_eq_right hr.ne, add_zero]

omit hq
namespace Lusztig
variable {D : Datum k ι} {i : ι} (hp : IsPrimitiveRoot (D.param i) l)

include hp

/-- At a primitive odd root, factorial powers of the period generator
are the divided powers indexed by multiples of the order. -/
theorem dp_order_pow (s : Half) (m : ℕ) :
    dp D s i l ^ m = (m.factorial : k) • dp D s i (m*l) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, mul_smul_comm, dp_mul, add_comm l, ← Nat.succ_mul,
      quantumChoose_mul_order hp odd hl, smul_smul, Nat.factorial_succ, Nat.cast_mul,
      mul_comm (m.factorial : k)]

theorem dp_residue_mul (s : Half) (m : ℕ) {r : ℕ} (hr : r < l) :
    dp D s i r * dp D s i (m*l) = dp D s i (r+m*l) := by
  rw [dp_mul, quantumChoose_residue hp odd hl m hr, one_smul]

variable [CharZero k]

/-- The first and the period divided powers generate every root string. -/
theorem dp_split (s : Half) (m : ℕ) {r : ℕ} (hr : r < l) :
    dp D s i (r + m*l) = (quantumFactorial (D.param i) r * (m.factorial : k))⁻¹ •
      (dp D s i 1 ^ r * dp D s i l ^ m) := by
  rw [ordinary_pow, dp_order_pow odd hl hp, smul_mul_assoc, mul_smul_comm, smul_smul (quantumFactorial (D.param i) r),
    dp_residue_mul odd hl hp s m hr, inv_smul_smul₀]
  exact mul_ne_zero (quantumFactorial_ne_zero_of_lt_order hp odd hl hr)
    (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

end Lusztig
end CatLib.QuantumGroup
