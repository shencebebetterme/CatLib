/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:28:11 +08:00
-/
module

public import CatLib.Classification.RankFive.CyclicQuartic.Input
public import Mathlib.Tactic

/-! # Two-place bounds from the indicator estimate

For a rational signed codegree of four, a lower bound on the sum of
the reciprocal and indicator weights forces each pair of places to have
mass at least 0.048. This is (6.4) of S. Palcoux, *Grothendieck rings
of rank 5*, §6.3. We use rational inequalities throughout.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.QuarticTrace
open CyclicQuartic
set_option maxHeartbeats 640000

private theorem cauchy_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    (x + y)^2 / (a + b) ≤ x^2 / a + y^2 / b := by
  field_simp
  nlinarith only [sq_nonneg (x*b-y*a)]

private theorem one_pair {v w : ℝ} (vp : 0 < v) (vc : 0 < 3/4-v)
    (norm : w^2/v + (1-w)^2/(3/4-v) ≤ 5)
    (h : 7/4 - 2*(v+w) ≤ 708/1000) : 48/1000 ≤ v := by
  by_contra! lt
  have lower : 473/1000 < w := by linarith only [lt,h]
  rw [div_add_div _ _ vp.ne' vc.ne',div_le_iff₀ (mul_pos vp vc)] at norm
  nlinarith only [norm,lt,lower,sq_nonneg (v-48/1000),sq_nonneg (w-473/1000),
    mul_pos (sub_pos.mpr lt) (sub_pos.mpr lower)]

private theorem two_pairs {v t w u : ℝ} (vp : 0 < v) (tp : 0 < t)
    (mass : v+t = 3/4) (trace : w+u = 1)
    (norm : w^2/v + u^2/t ≤ 5)
    (h : |2*(v+w) - 7/4| ≤ 708/1000) : |2*v - 3/4| ≤ 654/1000 := by
  have a : 48/1000 ≤ v := by
    have t0 : t = 3/4-v := by linarith only [mass]
    have u0 : u = 1-w := by linarith only [trace]
    rw [t0,u0] at norm
    exact one_pair vp (t0 ▸ tp) norm (by linarith only [(abs_le.mp h).1])
  have b : 48/1000 ≤ t := by
    have v0 : v = 3/4-t := by linarith only [mass]
    have w0 : w = 1-u := by linarith only [trace]
    rw [v0,w0,add_comm] at norm
    exact one_pair tp (v0 ▸ vp) norm (by linarith only [mass,trace,(abs_le.mp h).2])
  exact abs_le.mpr ⟨by linarith only [a],by linarith only [b,mass]⟩


/-- The exceptional pair bound at rational codegree four. -/
theorem sharpen {q y : Fin 4 → ℝ} {i : Fin 4} (hi : i ≠ 0)
    (pos : ∀ j, 0 < q j) (mass : ∑ j, q j = 3/4)
    (trace : ∑ j, y j = 1) (norm : ∑ j, (y j)^2 / q j ≤ 5)
    (h : |coeff (q+y) i| ≤ 708/1000) : |coeff q i| ≤ 654/1000 := by
  let e := Equiv.swap 1 i
  have a : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  have b : e 1 = i := Equiv.swap_apply_left _ _
  have pairs (w : Fin 4 → ℝ) :
      ∑ j, w j = w 0 + w i + (w (e 2) + w (e 3)) := by
    rw [← Equiv.sum_comp e w,Fin.sum_univ_four,a,b,add_assoc (w 0 + w i)]
  rw [coeff,mass]
  apply two_pairs (add_pos (pos 0) (pos i)) (add_pos (pos (e 2)) (pos (e 3)))
    ((pairs q).symm.trans mass) ((pairs y).symm.trans trace)
  · rw [pairs] at norm
    exact (add_le_add (cauchy_pair (pos 0) (pos i) _ _)
      (cauchy_pair (pos (e 2)) (pos (e 3)) _ _)).trans norm
  · simp only [coeff,Pi.add_apply,Finset.sum_add_distrib,mass,trace] at h
    convert h using 2
    ring

/-- The correction for an even conductor can exceed one third only
at conductor eight in degree two, or at a multiple of four of size
at least sixteen in the faithful degree-four mode. -/
theorem ratio_cases {a c : ℕ} (size : a = 1 ∧ 5 ≤ c ∨ a = 2 ∧ 15 ≤ c) :
    (a:ℝ) * ((c.gcd 4:ℝ)/c) ≤ 1/3 ∨
      (Even c ∧ 8*a ≤ c ∧ (a = 1 → c = 8)) := by
  by_cases low : (a:ℝ) * ((c.gcd 4:ℝ)/c) ≤ 1/3
  · exact Or.inl low
  right
  have cp : 0 < c := by omega
  have real : (c:ℝ) < 3 * a * c.gcd 4 := by
    rw [← mul_div_assoc,not_le,div_lt_div_iff₀ (by norm_num) (by positivity)] at low
    linarith only [low]
  have small : c < 3 * a * c.gcd 4 := by exact_mod_cast real
  have ub := small.trans_le (Nat.mul_le_mul_left _ (Nat.gcd_le_right c (by decide : 0 < 4)))
  rcases size with ⟨rfl,h⟩|⟨rfl,h⟩ <;>
    interval_cases c <;> first | decide | exact (absurd small (by decide))

theorem ratio_half {a c : ℕ} (size : a = 1 ∧ 5 ≤ c ∨ a = 2 ∧ 15 ≤ c) :
    (a:ℝ) * ((c.gcd 4:ℝ)/c) ≤ 1/2 := by
  rcases ratio_cases size with le|⟨_,big,_⟩
  · linarith only [le]
  have cp : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have le : (a:ℝ) * c.gcd 4 ≤ a * (4:ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left a (Nat.gcd_le_right c (by decide : 0 < 4))
  rw [← mul_div_assoc,div_le_iff₀ cp]
  linarith only [le,show 8*(a:ℝ) ≤ c by exact_mod_cast big]

theorem bound_708 {x : ℝ} (le : x^2 ≤ 1/2) : |x| ≤ 708/1000 := by
  rw [abs_le]
  constructor <;> nlinarith only [le]

theorem bound_578 {x : ℝ} (le : x^2 ≤ 1/3) : |x| ≤ 578/1000 := by
  rw [abs_le]
  constructor <;> nlinarith only [le]

/-- Both cyclic coefficients are bounded in terms of the rational
codegree. For the faithful mode, the sum of the real and imaginary
parts contributes the extra factor two. -/
theorem cutoff_of_indicator {a c g : ℕ} {q : Fin 4 → ℝ} {i : Fin 4} (hi : i ≠ 0)
    (pos : ∀ j, 0 < q j) (mass : ∑ j, q j = 1 - 1/(g:ℝ))
    (size : a = 1 ∧ 5 ≤ c ∨ a = 2 ∧ 15 ≤ c)
    (bound : (coeff q i)^2 ≤ (a:ℝ) * ((c.gcd 4:ℝ)/c))
    (extra : g = 4 → Even c → ∃ y : Fin 4 → ℝ, (∑ j, y j) = 1 ∧
      (∑ j, (y j)^2 / q j) ≤ 5 ∧ (coeff (q+y) i)^2 ≤ (a:ℝ) * (4/c)) :
    |coeff q i| ≤ cutoff g := by
  unfold cutoff
  split
  next four =>
    rcases ratio_cases size with lo|⟨even,big,_⟩
    · exact (bound_578 (bound.trans lo)).trans (by norm_num)
    obtain ⟨y,tr,norm,joint⟩ := extra four even
    apply sharpen hi pos (y:=y) (by rw [mass,four];norm_num) tr norm
    apply bound_708 (joint.trans ?_)
    have cp : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    rw [← mul_div_assoc,div_le_iff₀ cp]
    linarith only [show 8*(a:ℝ) ≤ c by exact_mod_cast big]
  next => exact bound_708 (bound.trans (ratio_half size))

end CatLib.RankFive.QuarticTrace
