/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:58:33 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicReciprocalBound
public import Mathlib.Data.Rat.Lemmas

/-! # The numerical part of the direct cubic reduction -/
@[expose] public section
namespace CatLib.RankFour

/-- Reciprocal-square sum before subtracting twice the normalized trace. -/
def cubicJ (p : ℝ) := 1-2*p+2*p^2

/-- The corrected moment bound forces equal rational codegrees three or four
and equal norms of the two cubic orbits (Theorem 8.4). -/
theorem cubic_moment_reduction {f g k s t : ℕ} {u v a b c : ℝ}
    (large : 3≤f) (div : f ∣ g) (gp : 0<g) (kp : 0<k) (sp : 0<s)
    (ap : 0<a) (cp : 0<c)
    (trace : b+g≤a+f) (norm : g^3*t^2=k*(f^3*s^2))
    (ordinary : u=cubicJ (1/f)-2*a/c) (signed : v=cubicJ (1/g)-2*b/(k*c))
    (squares : (1-1/(f:ℝ))^2/2+(1/(f:ℝ))^2≤u)
    (moment : (3/2)*(u+v)+(1/(f:ℝ)-2*(1/(f:ℝ))^2)+(1/(g:ℝ)-2*(1/(g:ℝ))^2)≤9/7) :
    g=f ∧ (f=3 ∨ f=4) ∧ k=1 := by
  let p : ℝ := 1/(f:ℝ)
  let q : ℝ := 1/(g:ℝ)
  have fp : 0<(f:ℝ) := by exact_mod_cast (show 0<f by omega)
  have pp : 0<p := one_div_pos.mpr fp
  have pl : p≤1/3 := by
    apply (div_le_div_iff₀ fp (by norm_num : (0:ℝ)<3)).mpr
    simpa using (show (3:ℝ)≤f by exact_mod_cast large)
  have qp : 0<q := one_div_pos.mpr (by exact_mod_cast gp)
  change u=cubicJ p-2*a/c at ordinary
  change v=cubicJ q-2*b/(k*c) at signed
  change (1-p)^2/2+p^2≤u at squares
  change (3/2)*(u+v)+(p-2*p^2)+(q-2*q^2)≤9/7 at moment
  have le := Nat.le_of_dvd gp div
  have ba : b≤a := by
    have e : (f:ℝ)≤g := by exact_mod_cast le
    linarith only [trace,e]
  have kk : (1:ℝ)≤k := by exact_mod_cast kp
  have diff : 2*b/(k*c)≤2*a/c := by
    apply (div_le_div_iff₀ (mul_pos (by positivity) cp) cp).mpr
    nlinarith [mul_nonneg (show 0≤(k:ℝ)-1 by linarith) (show 0≤a*c by positivity),
      mul_nonneg (sub_nonneg.mpr ba) cp.le]
  have equal : g=f := by
    by_contra ne
    have twice : 2*f≤g := by
      obtain ⟨m,rfl⟩ := div
      have mh : 2≤m := by by_contra! one; interval_cases m <;> simp_all
      exact (Nat.mul_comm f m) ▸ Nat.mul_le_mul_right _ mh
    have half : 2*q≤p := by
      dsimp [p,q]
      field_simp
      exact_mod_cast twice
    dsimp [cubicJ] at ordinary signed
    nlinarith only [moment,squares,ordinary,signed,diff,half,sq_nonneg q,
      mul_nonneg pp.le (sub_nonneg.mpr pl),pl]
  subst g
  have small : f≤4 := by
    by_contra! five
    have h : p≤1/5 := by
      apply (div_le_div_iff₀ fp (by norm_num : (0:ℝ)<5)).mpr
      simpa using (show (5:ℝ)≤f by exact_mod_cast (show 5≤f by omega))
    change v=cubicJ p-2*b/(k*c) at signed
    change (3/2)*(u+v)+(p-2*p^2)+(p-2*p^2)≤9/7 at moment
    nlinarith only [moment,squares,ordinary,signed,diff,h,sq_nonneg p]
  have ort : f=3 ∨ f=4 := by omega
  have ratio : t^2=k*s^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<f^3 by positivity)
    linear_combination norm
  have isk : IsSquare (k:ℚ) := by
    refine ⟨(t:ℚ)/s,?_⟩
    have h : (t:ℚ)^2=k*(s:ℚ)^2 := by exact_mod_cast ratio
    field_simp
    linear_combination -h
  obtain ⟨m,km⟩ := Rat.isSquare_natCast_iff.mp isk
  refine ⟨rfl,ort,?_⟩
  by_contra ne
  have four : 4≤k := by
    have two : 2≤m := by by_contra! one;interval_cases m <;> simp_all
    rw [km]
    nlinarith only [two]
  have quarter : 4*(2*b/(k*c))≤2*a/c := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos (by positivity) cp) cp).mpr
    have h : (4:ℝ)≤k := by exact_mod_cast four
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤a*c by positivity),
      mul_nonneg (sub_nonneg.mpr ba) cp.le]
  change v=cubicJ p-2*b/(k*c) at signed
  change (3/2)*(u+v)+(p-2*p^2)+(p-2*p^2)≤9/7 at moment
  dsimp [cubicJ] at ordinary signed
  nlinarith only [moment,squares,ordinary,signed,quarter,pl,sq_nonneg p]

end CatLib.RankFour
