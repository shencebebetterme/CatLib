/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:42:31 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.DividedTensor
import Mathlib.Tactic.FinCases

/-! # Divided-power bases for finite Weyl modules of quantum sl₂

In the basis `vᵢ = F⁽ⁱ⁾v₀`, the root operators have coefficients
`[n−i+1]` and `[i+1]`. The coefficient matrices make sense before
restricting to the alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open Matrix QuantumSL2Generator QuantumGroup

variable {k : Type} [Field k] (q : kˣ)
local notation "Q" => quantumInteger k q
local notation "w" => weight q

@[simp] theorem integer_zero : Q 0 = 0 := by simp [quantumInteger]

theorem integer_one (hq : (q : k) ≠ (q : k)⁻¹) : Q 1 = 1 := by
  simp [quantumInteger, div_self (sub_ne_zero.mpr hq)]

theorem factorial_ne_zero {n : ℕ} (h : ∀ j : ℕ, 0 < j → j ≤ n → Q j ≠ 0) :
    quantumFactorial q n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [quantumFactorial_succ]
    exact mul_ne_zero (ih fun j a b => h j a (by omega)) (h _ (by omega) le_rfl)

/-- The integer weight, before specialization of the toral generator. -/
def wt (n : ℕ) (i : Fin (n+1)) : ℤ := (n : ℤ) - 2 * i.val

/-- The ordinary action on the divided-power basis. -/
def act (n : ℕ) : Operators k (Fin (n+1))
  | E => Matrix.of fun i j => if i.val + 1 = j.val then Q ((n : ℤ) - i.val) else 0
  | F => Matrix.of fun i j => if j.val + 1 = i.val then Q i.val else 0
  | K => diagonal fun i => w (wt n i)
  | Kinv => diagonal fun i => w (-wt n i)

/-- The divided-power action for weights up to the first affine wall. -/
def moduleData (n : ℕ) : DividedOperators k (Fin (n+1)) where
  ops := act q n
  t d r := normalizedPower q (act q n d.gen) r
  wt := wt n

variable (n : ℕ)

theorem E_apply (i j : Fin (n+1)) :
    act q n E i j = if i.val + 1 = j.val then Q ((n : ℤ) - i.val) else 0 := rfl

theorem F_apply (i j : Fin (n+1)) :
    act q n F i j = if j.val + 1 = i.val then Q i.val else 0 := rfl

/-- Only the r-th upper diagonal can survive. -/
theorem raise_support (r : ℕ) (i j : Fin (n+1)) (h : i.val + r ≠ j.val) :
    (act q n E ^ r) i j = 0 := by
  induction r generalizing i with
  | zero => simp [Fin.ext_iff, show i.val ≠ j.val by omega]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun a _ => by
      rw [E_apply]
      split
      · rw [ih a (by omega), mul_zero]
      · rw [zero_mul]

theorem lower_support (r : ℕ) (i j : Fin (n+1)) (h : j.val + r ≠ i.val) :
    (act q n F ^ r) i j = 0 := by
  induction r generalizing i with
  | zero => simp [Fin.ext_iff, show i.val ≠ j.val by omega]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun a _ => by
      rw [F_apply]
      split
      · rw [ih a (by omega), mul_zero]
      · rw [zero_mul]

theorem E_pow_zero {r : ℕ} (hr : n < r) : act q n E ^ r = 0 :=
  Matrix.ext fun i j => raise_support q n r i j (by omega)

theorem F_pow_zero {r : ℕ} (hr : n < r) : act q n F ^ r = 0 :=
  Matrix.ext fun i j => lower_support q n r i j (by omega)

theorem conjugate_E :
    act q n K * act q n E = w 2 • (act q n E * act q n K) := by
  ext i j
  simp only [act,diagonal_mul,mul_diagonal,of_apply,Matrix.smul_apply,smul_eq_mul]
  split
  · rw [mul_left_comm, ← weight_add, show 2 + wt n j = wt n i by unfold wt; omega, mul_comm]
  · simp

theorem conjugate_F :
    act q n F * act q n Kinv = w (-2) • (act q n Kinv * act q n F) := by
  ext i j
  simp only [act,diagonal_mul,mul_diagonal,of_apply,Matrix.smul_apply,smul_eq_mul]
  split
  · rw [← mul_assoc, ← weight_add, show -2 + -wt n i = -wt n j by unfold wt; omega,
      mul_comm]
  · simp

theorem divided_zero (d : RootOperator) {r : ℕ} (hr : n < r) :
    (moduleData q n).t d r = 0 := by
  change (quantumFactorial q r)⁻¹ • (act q n d.gen ^ r) = 0
  cases d
  · rw [RootOperator.gen,E_pow_zero q n hr,smul_zero]
  · rw [RootOperator.gen,F_pow_zero q n hr,smul_zero]

theorem act_zero : act q 0 = (trivial k).ops := by
  funext g
  ext i j
  fin_cases i
  fin_cases j
  cases g <;> simp [act, trivial, wt]

theorem moduleData_zero : moduleData q 0 = trivial k := by
  have ht : (moduleData q 0).t = (trivial k).t := by
    funext d r
    cases r with
    | zero => simp [moduleData, normalizedPower, trivial]
    | succ r => rw [divided_zero q _ _ (by omega)]; simp [trivial]
  have hw : wt 0 = (trivial k).wt := by
    funext i
    fin_cases i
    simp [wt, trivial]
  exact (congrArg₂ (fun f g => DividedOperators.mk f g _) (act_zero q) ht).trans
    (congrArg (DividedOperators.mk _ _) hw)

variable (hq : (q : k) ≠ (q : k)⁻¹)
include hq

theorem act_one : act q 1 = standardAction q := by
  funext g
  ext i j
  fin_cases i <;> fin_cases j <;> cases g <;>
    norm_num [act, standardAction, wt, Matrix.single_apply, integer_one q hq, weight_eq]

theorem moduleData_one : moduleData q 1 = std q := by
  have ht : (moduleData q 1).t = (std q).t := by
    funext d r
    match r with
    | 0 => simp [moduleData, normalizedPower, std]
    | 1 => simp [moduleData, normalizedPower, quantumFactorial, integer_one q hq, act_one q hq, std]
    | r+2 => rw [divided_zero q _ _ (by omega)]; rfl
  have hw : wt 1 = (std q).wt := by
    funext i
    fin_cases i <;> norm_num [wt, std]
  exact (congrArg₂ (fun f g => DividedOperators.mk f g _) (act_one q hq) ht).trans
    (congrArg (DividedOperators.mk _ _) hw)

end CatLib.QuantumSL2.Weyl
