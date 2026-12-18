/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:08:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairMixing

/-! # The first possible masses of a weakly integral two-label obstruction -/

@[expose] public section
namespace CatLib.Frobenius.Tower.Perron

private theorem split_square {X Y R : ℕ} (hx : 0 < X) (hy : 0 < Y) (sq : R^2 = X*Y) :
    ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ 0 < g ∧ a.Coprime b ∧ X = a^2*g ∧ Y = b^2*g := by
  obtain ⟨a,b,cop,ha,hb⟩ := Nat.exists_coprime X R
  have hd := Nat.gcd_pos_of_pos_left R hx
  have pa := Nat.pos_of_mul_pos_right (ha ▸ hx : 0 < a * X.gcd R)
  have e : b^2 * X.gcd R = a * Y := by
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      _ = (b * X.gcd R)^2 := by ring
      _ = _ := by rw [← hb,sq,mul_right_comm a,← ha]
  obtain ⟨g,hg⟩ := (cop.pow_right 2).dvd_of_dvd_mul_left (show a ∣ b^2 * X.gcd R by rw [e]; simp)
  have y : Y = b^2*g := by
    apply Nat.eq_of_mul_eq_mul_left pa
    rw [← e,hg]
    ring
  have pos : 0 < b^2*g := y ▸ hy
  exact ⟨a,b,g,by omega,by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at pos,
    Nat.pos_of_mul_pos_left pos,cop,by rw [ha,hg]; ring,y⟩

theorem mixing_lower_bound {X Y R L : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (sq : R^2 = X*Y) (ly : L ≤ Y)
    (dx : X ∣ Y*L) (dy : Y ∣ X*L) (cs : X*Y + L ≤ (X+Y)*L)
    (miss : ¬ X ∣ (X+Y)^2) (even : ¬ X ∣ 4*Y) :
    130 ≤ X+Y := by
  obtain ⟨a,b,g,pa,pb,pg,cop,rfl,rfl⟩ := split_square hx hy sq
  have high : 3 ≤ a := by
    by_contra! h
    apply even
    have dv : a^2 ∣ 4 := by interval_cases a <;> decide
    rw [← mul_assoc]
    exact Nat.mul_dvd_mul_right (dv.trans (dvd_mul_right _ _)) g
  have cop' := (cop.pow_left 2).pow_right 2
  rw [mul_right_comm (b^2)] at dx
  rw [mul_right_comm (a^2)] at dy
  have dv := cop'.mul_dvd_of_dvd_of_dvd
    (cop'.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right pg dx))
    (cop'.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right pg dy))
  have pl : 0 < L := by
    by_contra! h
    have t := Nat.mul_pos hx hy
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at cs
    omega
  have lo := Nat.le_of_dvd pl dv
  have gap : a^2 < g := by
    have le := Nat.le_of_mul_le_mul_right (lo.trans (ly.trans_eq (mul_comm _ _))) (by positivity)
    refine lt_of_le_of_ne le fun eq => miss ?_
    rw [← add_mul,mul_pow,← eq,← pow_two]
    exact dvd_mul_left _ _
  by_contra! small
  have ha : a = 3 := by
    by_contra h
    have a4 : 4 ≤ a := by omega
    have a16 : 16 ≤ a^2 := by nlinarith
    nlinarith [Nat.mul_le_mul a16 (show 17 ≤ g by omega)]
  subst a
  norm_num at gap small lo dv
  have hb : b = 1 := by
    by_contra h
    have b4 : 4 ≤ b^2 := by nlinarith [show 2 ≤ b by omega]
    nlinarith [Nat.mul_le_mul b4 (show 10 ≤ g by omega)]
  subst b
  norm_num at ly cs small dv lo
  have : L = 9 := by omega
  subst L
  nlinarith [show g ≤ 12 by omega]

end CatLib.Frobenius.Tower.Perron
