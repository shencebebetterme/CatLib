/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:48:23 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBKernel
public import CatLib.Modular.WZW.TypeBColumnPosition

/-! # Interpolation on the orthogonal exterior labels

At each integral column the generating polynomial lacks exactly one
reciprocal pair. Restoring it gives a polynomial independent of the label.
The resulting three-term recurrence identifies the elementary probes of
degrees below r as interpolation functions on any r of these labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Polynomial Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
local notation "T" => DynkinType.B n hn
local notation "J" => Fin (n+1)

theorem missing_ne_zero (s : J) : missing hn k s ≠ 0 := pow_ne_zero _ (halfStep_ne_zero hn k)

include hk in
theorem missing_sum_injective :
    Function.Injective (fun s : J => missing hn k s + (missing hn k s)⁻¹) := by
  have hlt : 2*n+1 ≤ (T).shiftedLevel k := by
    rw [DynkinType.shiftedLevel, DynkinType.dualCoxeter_B]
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
  · have eq := (halfStep_primitive hn k).pow_inj (i := 2*(n-i.val)+1) (j := 2*(n-j.val)+1)
      (by omega) (by omega) (sub_eq_zero.mp h)
    omega
  have hp : halfStep hn k ^ ((2*(n-i.val)+1) + (2*(n-j.val)+1)) = halfStep hn k ^ 0 := by
    rw [pow_add, pow_zero]
    exact sub_eq_zero.mp h
  have := (halfStep_primitive hn k).pow_inj (by omega) (by omega) hp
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
        halfStep hn k ^ (2*(n-1-i.val + if i.val < r.val then 1 else 0) + 1) := by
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

theorem elementary_recurrence (i : J) (m : ℕ) :
    elementary hn k ((B) i.val).val (m+1) +
        elementary hn k ((B) i.val).val m * (missing hn k i + (missing hn k i)⁻¹) +
        (if m = 0 then 0 else elementary hn k ((B) i.val).val (m-1)) =
      (poly hn k ((B) 0).val * quadratic (missing hn k 0)).coeff (m+1) := by
  rw [← poly_missing hn hk i, quadratic_eq (missing_ne_zero hn i)]
  simp only [elementary,mul_add,mul_one,pow_two,← mul_assoc,coeff_add,coeff_mul_C,coeff_mul_X]
  cases m <;> simp [coeff_mul_X]

theorem elementary_independent (r : ℕ) (R : Finset J) (hr : R.card ≤ r) (f : J → ℂ)
    (h : ∀ m < r, ∑ j ∈ R, f j * elementary hn k ((B) j.val).val m = 0) :
    ∀ j ∈ R, f j = 0 :=
  VectorKernel.independent_of_recurrence _ (missing_sum_injective hn hk)
    (fun j => elementary hn k ((B) j.val).val)
    (fun m => (poly hn k ((B) 0).val * quadratic (missing hn k 0)).coeff (m+1))
    (fun _ => elementary_zero _ _ _) (elementary_recurrence hn hk) r R hr f h

end CatLib.WZW.TypeB
