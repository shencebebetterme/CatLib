/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:38:29 +08:00
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Integer normalization and Schur's inequality for the cubic codegree -/
@[expose] public section
namespace CatLib.RankFour

/-- The two d-number divisibilities and the square discriminant of the
character table force trace `r*A` and norm `r^3*s^2` in Lemma 8.3. -/
theorem cubic_trace_norm_normalization {r a h z : ℕ} (rp : 0<r) (ap : 0<a) (hp : 0<h)
    (trace : r*h ∣ a^3) (middle : (r*h)^2 ∣ ((r-1)*h)^3)
    (square : z^2 = r*(r*h)) :
    ∃ A s : ℕ,0<A ∧ 0<s ∧ a=r*A ∧ r*h=r^3*s^2 := by
  have cop : r.Coprime (r-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
    simp
  have hm : r^2 ∣ (r-1)^3*h := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0<h^2 by positivity)
    convert middle using 1 <;> ring
  have rd := ((cop.pow_left 2).pow_right 3).dvd_of_dvd_mul_left hm
  obtain ⟨t,ht⟩ := rd
  obtain ⟨A,eqA⟩ : r ∣ a := (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp
    (dvd_trans (show r^3 ∣ r*h from ⟨t,by rw [ht];ring⟩) trace)
  obtain ⟨s,eqz⟩ : r^2 ∣ z := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (show (r^2)^2 ∣ z^2 from ⟨t,by rw [square,ht];ring⟩)
  have hs : h=r^2*s^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<r^2 by positivity)
    calc
      r^2*h = z^2 := by rw [square];ring
      _ = r^2*(r^2*s^2) := by rw [eqz];ring
  exact ⟨A,s,by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at eqA;omega,
    by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hs;omega,eqA,by rw [hs];ring⟩

private theorem strict_schur_descending {x y z : ℝ} (pos : 0<z) (yz : z≤y)
    (xy : y≤x) (ne : x≠z) :
    4*(x+y+z)*(x*y+y*z+z*x) < (x+y+z)^3+9*x*y*z := by
  have p : 0<(x-y)^2*(x+y-z)+z*(x-z)*(y-z) := by
    have xz : 0<x-z := sub_pos.mpr (lt_of_le_of_ne (yz.trans xy) ne.symm)
    rcases xy.eq_or_lt with eq|lt
    · rw [eq]
      nlinarith only [mul_pos (mul_pos pos xz) xz]
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sq_pos_of_pos (sub_pos.mpr lt)) (by linarith))
        (mul_nonneg (mul_nonneg pos.le (sub_nonneg.mpr (yz.trans xy))) (sub_nonneg.mpr yz))
  linarith only [p]

/-- Strict Schur for three distinct positive roots, in a symmetric form. -/
theorem cubic_strict_schur {x y z : ℝ} (px : 0<x) (py : 0<y) (pz : 0<z)
    (dxy : x≠y) (dyz : y≠z) (dxz : x≠z) :
    4*(x+y+z)*(x*y+y*z+z*x) < (x+y+z)^3+9*x*y*z := by
  rcases le_total x y with xy|yx <;> rcases le_total x z with xz|zx <;> rcases le_total y z with yz|zy
  all_goals first
    | linarith only [strict_schur_descending px xy yz dxz.symm]
    | linarith only [strict_schur_descending px xz zy dxy.symm]
    | linarith only [strict_schur_descending py yx xz dyz.symm]
    | linarith only [strict_schur_descending py yz zx dxy]
    | linarith only [strict_schur_descending pz zx xy dyz]
    | linarith only [strict_schur_descending pz zy yx dxz]

end CatLib.RankFour
