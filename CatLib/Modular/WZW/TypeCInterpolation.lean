/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:21:03 +08:00
-/
module

public import CatLib.Modular.WZW.TypeCKernel

/-! # Interpolation on the fundamental symplectic labels

At each fundamental label the generating polynomial lacks exactly one
reciprocal pair. Restoring it gives a polynomial independent of the label.
The resulting three-term recurrence identifies the elementary probes of
degrees below r as interpolation functions on any r of these labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open Polynomial Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => DynkinType.C n hn
local notation "J" => Fin (n+1)

def missing (hn : 2 ≤ n) (k : ℕ) (s : J) : ℂ := v hn k ^ (n+1-s.val)

theorem missing_ne_zero (s : J) : missing hn k s ≠ 0 := pow_ne_zero _ (v_ne_zero hn k)

include hk in
theorem missing_sum_injective :
    Function.Injective (fun s : J => missing hn k s + (missing hn k s)⁻¹) := by
  have hlt (i : J) : 0 < n+1-i.val ∧ n+1-i.val < (T).shiftedLevel k := by
    rw [DynkinType.shiftedLevel, DynkinType.dualCoxeter_C]
    omega
  intro i j he
  have hi := missing_ne_zero hn (k := k) i
  have hj := missing_ne_zero hn (k := k) j
  have hm : (missing hn k i - missing hn k j) * (missing hn k i * missing hn k j - 1) = 0 := by
    dsimp only at he
    field_simp at he
    linear_combination he
  have := hlt i
  have := hlt j
  rcases mul_eq_zero.mp hm with h|h
  · have eq := (v_primitive hn k).pow_inj (i := n+1-i.val) (j := n+1-j.val)
      (by omega) (by omega) (sub_eq_zero.mp h)
    omega
  have hp : v hn k ^ (n+1-i.val + (n+1-j.val)) = v hn k ^ 0 := by
    rw [pow_add, pow_zero]
    exact sub_eq_zero.mp h
  have := (v_primitive hn k).pow_inj (by omega) (by omega) hp
  omega

local notation "B" => exterior hn hk

/-- Reinserting the omitted letter pair restores a fixed polynomial. -/
theorem poly_missing (s : J) :
    poly hn k ((B) s.val).val * quadratic (missing hn k s) =
      poly hn k ((B) 0).val * quadratic (missing hn k 0) := by
  induction s using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [← ih]
    let L (r : J) (i : Fin n) := letter hn k ((B) r.val).val i
    have he (r : J) (i : Fin n) : L r i =
        v hn k ^ (n-i.val + if i.val < r.val then 1 else 0) := by
      unfold L
      rw [letter_eq,position_exterior hn hk r.val (by omega)]
    have h₁ : L j.succ j = missing hn k j.castSucc := by
      rw [he,missing]
      congr 1
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    have h₂ : L j.castSucc j = missing hn k j.succ := by
      rw [he,missing]
      congr 1
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    have h₃ : ∏ i ∈ univ.erase j, quadratic (L j.succ i) =
        ∏ i ∈ univ.erase j, quadratic (L j.castSucc i) := by
      apply prod_congr rfl
      intro i hi
      have := ne_of_mem_erase hi
      rw [he,he]
      congr 2
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    change (∏ i, quadratic (L j.succ i)) * quadratic (missing hn k j.succ) =
      (∏ i, quadratic (L j.castSucc i)) * quadratic (missing hn k j.castSucc)
    rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i => quadratic (L j.castSucc i))
      (mem_univ j), h₃, h₁, h₂]
    ring

theorem elementary_independent (r : ℕ) (R : Finset J) (hr : R.card ≤ r) (f : J → ℂ)
    (h : ∀ m < r, ∑ j ∈ R, f j * elementary hn k ((B) j.val).val m = 0) :
    ∀ j ∈ R, f j = 0 := by
  let P := poly hn k ((B) 0).val * quadratic (missing hn k 0)
  refine VectorKernel.independent_of_recurrence _ (missing_sum_injective hn hk)
    (fun j => elementary hn k ((B) j.val).val) (fun m => P.coeff (m+1))
    (fun _ => elementary_zero _ _ _) ?_ r R hr f h
  intro i m
  unfold P
  rw [← poly_missing hn hk i, quadratic_eq (missing_ne_zero hn i)]
  simp only [elementary,mul_add,mul_one,pow_two,← mul_assoc,coeff_add,coeff_mul_C,coeff_mul_X]
  cases m <;> simp [coeff_mul_X]

end CatLib.WZW.TypeC
