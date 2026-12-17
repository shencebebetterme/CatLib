/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:37:03 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDPhase
public import CatLib.Modular.WZW.TypeDKernel

/-! # Detecting signed vector steps with the even orthogonal kernel

At a root of the original kernel, only a change of the corresponding
reciprocal pair is detected. The only undetected steps reflect the
first or the last orthogonal coordinate across a midpoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
local notation "T" => D n hn
local notation "J" => Bool × Fin n
local notation "κ" => shiftedLevel (T) k

private theorem linear_eq_zero {x z : ℂ} (hx : x ≠ 0) :
    1 + (-1 / x) * z = 0 ↔ z = x := by
  rw [neg_div, neg_mul, ← sub_eq_add_neg, one_div, sub_eq_zero, eq_comm]
  exact ⟨fun e => mul_left_cancel₀ (inv_ne_zero hx) (e.trans (inv_mul_cancel₀ hx).symm),
    by rintro rfl; exact inv_mul_cancel₀ hx⟩

theorem kernel_eq_zero_iff (a b : Fin n → ℕ) (i : Fin n) :
    kernel hn k b (-1 / letter hn k a i) = 0 ↔ ∃ l, y hn k b l = y hn k a i := by
  rw [kernel,prod_eq_zero_iff]
  refine exists_congr fun l => ?_
  simp only [mem_univ,true_and]
  rw [mul_eq_zero,linear_eq_zero (letter_ne_zero hn k _ _),
    linear_eq_zero (letter_ne_zero hn k _ _), y_eq_iff]
  have hl := letter_ne_zero hn k b l
  rw [show (letter hn k b l)⁻¹ = letter hn k a i ↔
      letter hn k b l * letter hn k a i = 1 from ⟨by
    intro he; rw [← he,mul_inv_cancel₀ hl],fun he => (eq_inv_of_mul_eq_one_right he).symm⟩]

theorem y_shift_other (a b : Fin n → ℕ) (j : J)
    (h : (fun l => (b l : ℤ)) = (fun l => (a l : ℤ)) + step j)
    (l : Fin n) (hl : l ≠ j.2) : y hn k b l = y hn k a l := by
  have he : letter hn k b l = letter hn k a l := by
    rw [letter_eq,position_shift hn a b j h,ite_eq_right hl,add_zero,letter_eq]
  rw [y,y,he]

theorem kernel_shift_iff (a : Weight (T) k) (b : Fin n → ℕ) (i : Fin n) (j : J)
    (h : (fun l => (b l : ℤ)) = a.degree + step j) :
    kernel hn k b (-1 / letter hn k a.val i) ≠ 0 ↔
      i = j.2 ∧ y hn k b j.2 ≠ y hn k a.val j.2 := by
  rw [ne_eq,kernel_eq_zero_iff, not_exists]
  constructor
  · intro he
    have e : i = j.2 := by
      by_contra ne
      exact he i (y_shift_other hn k a.val b j h i ne)
    subst i
    exact ⟨rfl,he _⟩
  rintro ⟨rfl,he⟩ l
  by_cases e : l = j.2
  · rwa [e]
  rw [y_shift_other hn k a.val b j h _ e]
  exact (y_injective hn k a).ne e

private theorem position_dvd (a : Weight (T) k) (j : Fin n) (u : ℤ)
    (hu : -1 ≤ u ∧ u ≤ 1) :
    ((κ) : ℤ) ∣ position hn a.val j + u ↔
      (j.val+1 = n ∧ position hn a.val j + u = 0) ∨
      (j.val = 0 ∧ position hn a.val j + u = ((κ) : ℤ)) := by
  let x := position hn a.val j + u
  have hp : 0 < ((κ) : ℤ) := by exact_mod_cast (T).shiftedLevel_pos k
  have lower (hj : j.val+1 < n) : 0 < x ∧ x < 2*((κ) : ℤ) := by
    let i : Fin n := ⟨j.val+1,hj⟩
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := position_pair_bounds hn a j i (show j.val < j.val+1 from by omega)
    unfold x
    omega
  have upper (hj : 0 < j.val) : -((κ) : ℤ) < x ∧ x < ((κ) : ℤ) := by
    let i : Fin n := ⟨0,by omega⟩
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := position_pair_bounds hn a i j hj
    unfold x
    omega
  change ((κ) : ℤ) ∣ x ↔ (j.val+1 = n ∧ x = 0) ∨ (j.val = 0 ∧ x = ((κ) : ℤ))
  constructor
  · intro hd
    by_cases hj : 0 < j.val
    · have hb := upper hj
      have hz : x = 0 := by
        rcases lt_trichotomy x 0 with h|h|h
        · have := Int.le_of_dvd (by omega : 0 < -x) (dvd_neg.mpr hd)
          omega
        · exact h
        · have := Int.le_of_dvd h hd
          omega
      exact Or.inl ⟨by by_contra h; have := lower (by omega); omega,hz⟩
    have hb := lower (by omega)
    have hle := Int.le_of_dvd hb.1 hd
    refine Or.inr ⟨by omega, ?_⟩
    by_contra h
    have := Int.le_of_dvd (show 0 < x - ((κ) : ℤ) by omega) (dvd_sub hd (dvd_refl _))
    omega
  rintro (⟨_,h⟩|⟨_,h⟩) <;> simp [h]

theorem y_shift_eq_iff (a : Weight (T) k) (b : Fin n → ℕ) (j : J)
    (h : (fun l => (b l : ℤ)) = a.degree + step j) :
    y hn k b j.2 = y hn k a.val j.2 ↔
      (j.2.val+1 = n ∧ position hn a.val j.2 + (if j.1 then 1 else -1) = 0) ∨
      (j.2.val = 0 ∧ position hn a.val j.2 + (if j.1 then 1 else -1) = ((κ) : ℤ)) := by
  have hnz : letter hn k b j.2 ≠ letter hn k a.val j.2 := by
    rcases j with ⟨s,j⟩
    cases s with
    | false =>
      rw [letter_shift_neg hn k a.val b j h, ite_eq_left rfl]
      intro e
      have he : (v hn k)⁻¹ = 1 := mul_left_cancel₀ (letter_ne_zero hn k _ _)
        (e.trans (mul_one _).symm)
      exact v_ne_one hn k (inv_eq_one.mp he)
    | true =>
      rw [letter_shift hn k a.val b j h, ite_eq_left rfl]
      exact fun e => v_ne_one hn k
        (mul_left_cancel₀ (letter_ne_zero hn k _ _) (e.trans (mul_one _).symm))
  rw [y_eq_iff, or_iff_right hnz, letter_eq, letter_eq,
    ← zpow_add₀ (halfStep_ne_zero hn k), position_shift hn a.val b j h, ite_eq_left rfl]
  have he (p : ℤ) : p + (if j.1 then 2 else -2) + p = 2 * (p + if j.1 then 1 else -1) := by
    split <;> omega
  rw [he,zpow_mul,show halfStep hn k ^ (2 : ℤ) = v hn k by simpa using halfStep_sq hn k,
    (v_primitive hn k).zpow_eq_one_iff_dvd]
  exact position_dvd hn k a j.2 _ (by split <;> omega)

end CatLib.WZW.TypeD
