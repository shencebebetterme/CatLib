/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:35:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairRow490

/-! # The remaining odd pair parameters below 650 -/

@[expose] public section
namespace CatLib.Frobenius.Tower.Perron
set_option maxHeartbeats 2400000

theorem link_34 (r l : ℤ) (hr : 0 ≤ r) (hl : 0 ≤ l)
    (h : 3*r+4*l ∣ 2*(4*r-3*l)) : 125 ∣ (r-2*l)*(3*r+4*l) := by
  obtain ⟨k,hk⟩ := h
  by_cases z : 3*r+4*l = 0
  · rw [z,mul_zero]; exact dvd_zero _
  have hp : 0 < 3*r+4*l := by omega
  have low : -1 ≤ k := by
    by_contra! e
    linarith [mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) hp.le]
  have high : k ≤ 2 := by
    by_contra! e
    linarith [mul_le_mul_of_nonneg_left (show 3 ≤ k by omega) hp.le]
  interval_cases k
  · obtain ⟨t,e,f⟩ : ∃ t, r = 2*t ∧ l = 11*t := ⟨r/2,by omega,by omega⟩
    rw [e,f]; exact ⟨-8*t^2,by ring⟩
  · obtain ⟨t,e,f⟩ : ∃ t, r = 3*t ∧ l = 4*t := ⟨r/3,by omega,by omega⟩
    rw [e,f]; exact ⟨-t^2,by ring⟩
  · rw [show r-2*l = 0 by omega,zero_mul]; exact dvd_zero _
  · rw [show r = 7*l by omega]; exact ⟨l^2,by ring⟩

private theorem ranges {L d g : ℕ} (pg : 0 < g) (hd : 2 ≤ d) (dn : d^2 ∣ g)
    (dvd : L ∣ g+g/d^2) (lo : 490 ≤ L*g) (hi : L*g < 650)
    (ten : L = 10 → 3 ≤ d ∧ ¬ 9 ∣ 4*g) (sv : L = 17 → ¬ 16 ∣ 4*g)
    (ls : L = 10 ∨ L = 13 ∨ L = 17 ∨ L = 25 ∨ L = 26) :
    (L = 10 ∧ d = 7 ∧ g = 49) ∨ (L = 25 ∧ d = 2 ∧ g = 20) := by
  have bound : d ≤ 8 := by
    have h := Nat.le_of_dvd pg dn
    have : 10*g ≤ L*g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  rcases ls with rfl|rfl|rfl|rfl|rfl <;>
    interval_cases d <;> norm_num at dn dvd ⊢ <;> omega

theorem square_gap {A B d g : ℕ} (pa : 0 < A) (pb : 0 < B) (pg : 0 < g)
    (cop : A.Coprime B) (miss : ¬ A^2 ∣ 4*g) (ab : A ≤ d*B) (hd : 1 < d^2) (dn : d^2 ∣ g)
    (dv : A^2+B^2 ∣ g+g/d^2)
    (lo : 490 ≤ (A^2+B^2)*g) (hi : (A^2+B^2)*g < 650) :
    A = 3 ∧ ((B = 1 ∧ d = 7 ∧ g = 49) ∨ (B = 4 ∧ d = 2 ∧ g = 20)) := by
  have a3 : 3 ≤ A := by
    by_contra! h
    apply miss
    exact (show A^2 ∣ 4 by interval_cases A <;> decide).trans (dvd_mul_right _ _)
  have pd : 2 ≤ d := by nlinarith
  have lim : A^2+B^2 ≤ 28 := by
    have h := Nat.le_of_dvd (by positivity) dv
    have aux := Nat.mul_div_le g (d^2)
    have b := Nat.mul_le_mul_right (g/d^2) (show 4 ≤ d^2 by nlinarith)
    by_contra! t
    have g23 : 24 ≤ g := by omega
    have := Nat.mul_le_mul t g23
    omega
  have a5 : A ≤ 5 := by nlinarith
  have b4 : B ≤ 4 := by nlinarith
  have choices : (A = 3 ∧ B = 1) ∨ (A = 3 ∧ B = 4) ∨ (A = 4 ∧ B = 3) ∨
      A^2+B^2 = 13 ∨ A^2+B^2 = 17 ∨ A^2+B^2 = 26 := by
    interval_cases A <;> interval_cases B <;> first | decide | (revert cop lim; decide)
  have lys : A^2+B^2 = 10 ∨ A^2+B^2 = 13 ∨ A^2+B^2 = 17 ∨ A^2+B^2 = 25 ∨ A^2+B^2 = 26 := by
    rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h|h|h <;> omega
  have ten : A^2+B^2 = 10 → 3 ≤ d ∧ ¬ 9 ∣ 4*g := by
    intro h
    rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|q|q|q <;> omega
  have sv : A^2+B^2 = 17 → ¬ 16 ∣ 4*g := by
    intro h
    have a : A = 4 := by interval_cases A <;> interval_cases B <;> (revert h; decide)
    subst A
    exact miss
  have ans := ranges pg pd dn dv lo hi ten sv lys
  rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h|h|h <;> norm_num at ans miss ⊢ <;> omega

end CatLib.Frobenius.Tower.Perron
