/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:40:07 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDKernel
public import CatLib.Modular.WZW.TypeDColumnPosition

/-! # Interpolation on the orthogonal exterior labels

At each integral column the generating polynomial lacks exactly one
reciprocal pair. Restoring it gives a polynomial independent of the label.
The resulting three-term recurrence identifies the elementary probes of
degrees below r as interpolation functions on any r of these labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open Polynomial Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
local notation "T" => DynkinType.D n hn
local notation "J" => Fin (n+1)

def missing (hn : 4 ≤ n) (k : ℕ) (s : J) : ℂ := v hn k ^ (n-s.val)

theorem missing_ne_zero (s : J) : missing hn k s ≠ 0 := pow_ne_zero _ (v_ne_zero hn k)

include hk in
theorem missing_sum_injective :
    Function.Injective (fun s : J => missing hn k s + (missing hn k s)⁻¹) := by
  have hlt : 2*n ≤ (T).shiftedLevel k := by
    rw [DynkinType.shiftedLevel, DynkinType.dualCoxeter_D]
    omega
  intro i j he
  have hi := missing_ne_zero hn (k := k) i
  have hj := missing_ne_zero hn (k := k) j
  have hm : (missing hn k i - missing hn k j) * (missing hn k i * missing hn k j - 1) = 0 := by
    dsimp only at he
    field_simp at he
    linear_combination he
  by_contra ne
  rcases mul_eq_zero.mp hm with h|h
  · have eq := (v_primitive hn k).pow_inj (i := n-i.val) (j := n-j.val)
      (by omega) (by omega) (sub_eq_zero.mp h)
    omega
  have hp : v hn k ^ (n-i.val + (n-j.val)) = v hn k ^ 0 := by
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
        v hn k ^ (n-1-i.val + if i.val < r.val then 1 else 0) := by
      unfold L
      exact letter_exterior hn hk k r.val (by omega) i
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

theorem elementary_opposite (p : ℕ) (m : ℕ) :
    elementary hn p (opposite hn hk).val m = elementary hn p ((B) n).val m := by
  suffices poly hn p (opposite hn hk).val = poly hn p ((B) n).val from
    congrArg (fun p : ℂ[X] => p.coeff m) this
  refine prod_congr rfl fun i _ => ?_
  rw [quadratic_eq (letter_ne_zero hn p _ _),quadratic_eq (letter_ne_zero hn p _ _),
    show letter hn p (opposite hn hk).val i + (letter hn p (opposite hn hk).val i)⁻¹ = _ from
      y_opposite hn hk p i]
  rfl

end CatLib.WZW.TypeD
