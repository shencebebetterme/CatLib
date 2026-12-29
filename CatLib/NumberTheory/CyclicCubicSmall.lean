/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:01:31 +08:00
-/
module

public import CatLib.NumberTheory.CyclicCubicOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Short elements in the real cubic order of discriminant 49

A positive first coordinate and a small trace of the square place
strong restrictions on an integer in this field. The trace-three case
is constant, the trace-five case gives the real cyclotomic periods up
to sign, and trace seven is impossible.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicCubic
set_option maxHeartbeats 900000

theorem charpoly (v : Triple) (i : Fin 3) :
    v i^3 - tr v * v i^2 + middle v * v i - norm v = 0 := by
  unfold tr middle norm
  fin_cases i <;> simp <;> ring

def squareTrace (v : Triple) : ℝ := tr (v^2)

theorem squareTrace_eq (v : Triple) : 3*squareTrace v = tr v^2 + 2*spread v := by
  simp only [squareTrace,spread,tr,middle,Pi.pow_apply]
  ring

theorem Order.independent (O : Order) {v : Triple} (hv : v ∈ O.toSubring)
    (p : 0 < spread v) (a b c : ℤ) (rel : (a : ℝ) + b*v 0 + c*(v 0)^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let w := (a:Triple) + (b:Triple)*v + (c:Triple)*v^2
  have wmem : w ∈ O.toSubring := O.add_mem (O.add_mem (intCast_mem O.toSubring a)
    (O.mul_mem (intCast_mem O.toSubring b) hv)) (O.mul_mem (intCast_mem O.toSubring c) (O.pow_mem hv 2))
  have hz : w 0 = 0 := by simpa [w] using rel
  have sp : spread w = 0 := by
    by_contra h
    exact (O.nonsingular wmem ((spread_nonneg _).lt_of_ne (Ne.symm h))).1 (by simp [norm,hz])
  have hw (i : Fin 3) : (a:ℝ) + b * v i + c * (v i)^2 = 0 := by
    have r := spread_zero w sp
    have e : w i = 0 := by
      fin_cases i
      · exact hz
      · exact r.1.symm.trans hz
      · exact r.2.symm.trans (r.1.symm.trans hz)
    simpa [w] using e
  have h := (O.nonsingular hv p).2
  unfold alternant at h
  obtain ⟨s,e⟩ := mul_ne_zero_iff.mp h
  obtain ⟨f,g⟩ := mul_ne_zero_iff.mp s
  have pair (i j : Fin 3) (ne : v i - v j ≠ 0) :
      (b:ℝ) + c * (v i + v j) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left ne
    linear_combination hw i - hw j
  have r := pair 0 1 f
  have t := pair 1 2 g
  have cc : (c:ℝ) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left e
    linear_combination t - r
  have bb : (b:ℝ) = 0 := by simpa [cc] using r
  have aa : (a:ℝ) = 0 := by simpa [cc,bb] using rel
  exact_mod_cast And.intro aa (And.intro bb cc)

namespace Order.Minimal

variable {O : Order} {w v : Triple} (m : O.Minimal w) (seven : spread w = 7)
include m seven

theorem trace_gap (hv : v ∈ O.toSubring) (positive : 0 < v 0) :
    (squareTrace v = 3 ∧ v = 1) ∨ (5 ≤ squareTrace v ∧ squareTrace v ≠ 7) := by
  by_cases h : spread v = 0
  · obtain ⟨a,rfl⟩ := O.fixed hv (spread_zero _ h).1
    have pa : 0 < a := by simpa using positive
    rcases eq_or_lt_of_le (show 1 ≤ a by omega) with e|e
    · subst a
      left
      norm_num [squareTrace,tr]
    have g : (2:ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
    right
    simp only [squareTrace,tr,Pi.pow_apply,Pi.intCast_apply]
    constructor <;> nlinarith
  have p := (spread_nonneg _).lt_of_ne (Ne.symm h)
  have low := m.least v hv p
  rw [seven] at low
  obtain ⟨a,ha⟩ := O.trace_int hv
  obtain ⟨b,hb⟩ := O.trace_int (O.pow_mem hv 2)
  change squareTrace v = b at hb
  have t := squareTrace_eq v
  have g : (14:ℝ) ≤ 3*b := by linarith [sq_nonneg (tr v)]
  have gi : (14:ℤ) ≤ 3*b := by exact_mod_cast g
  refine .inr ⟨by rw [hb]; exact_mod_cast (show 5 ≤ b by omega),fun eq => ?_⟩
  obtain ⟨c,hc⟩ := m.spread_multiple hv
  rw [seven] at hc
  have u : c = 1 := by
    have r : (1:ℝ) ≤ c := by linarith
    have s : (c:ℝ) < 2 := by linarith [sq_nonneg (tr v)]
    have i : 1 ≤ c := by exact_mod_cast r
    have j : c < 2 := by exact_mod_cast s
    omega
  rw [u,Int.cast_one,mul_one] at hc
  rw [ha,hc,eq] at t
  have q : a^2 = 7 := by
    exact_mod_cast (show (a:ℝ)^2 = 7 by nlinarith)
  have e : -3 < a ∧ a < 3 := by constructor <;> nlinarith
  have d : a ≤ 2 ∧ -2 ≤ a := by omega
  nlinarith

theorem trace_five (hv : v ∈ O.toSubring) (hq : squareTrace v = 5) :
    (v 0)^3 + (v 0)^2 - 2*(v 0) - 1 = 0 ∨ (v 0)^3 - (v 0)^2 - 2*(v 0) + 1 = 0 := by
  have q := squareTrace_eq v
  have p : 0 < spread v := by
    refine (spread_nonneg _).lt_of_ne fun h => ?_
    obtain ⟨a,rfl⟩ := O.fixed hv (spread_zero _ h.symm).1
    simp only [squareTrace,tr,Pi.pow_apply,Pi.intCast_apply] at hq
    have u : 3 * a^2 = 5 := by exact_mod_cast (show 3*(a:ℝ)^2 = 5 by linarith)
    omega
  have f : spread v = 7 := by
    rcases O.spread_gap hv p with g|g|g
    · exact g
    all_goals linarith [sq_nonneg (tr v)]
  have t : tr v ^ 2 = 1 := by linarith
  have u : middle v = -2 := by unfold spread at f; linarith
  obtain ⟨b,hb⟩ := m.alternant_multiple hv
  rw [seven] at hb
  have bn : b ≠ 0 := fun h => (O.nonsingular hv p).2 (by rw [hb,h]; simp)
  have h := discriminant v
  rw [u,f,hb] at h
  have lb : (1323:ℝ)*b^2 ≤ 1372 := by
    linarith only [h,sq_nonneg (27 * norm v - 9 * tr v * (-2) + 2 * tr v ^ 3)]
  have bd : (1323:ℤ)*b^2 ≤ 1372 := by exact_mod_cast lb
  have ub : b^2 = 1 := by have := sq_pos_of_ne_zero bn; omega
  have e : 27*(7*(b:ℝ))^2 = 1323 := by
    rw [mul_pow,show (b:ℝ)^2 = 1 by exact_mod_cast ub]
    norm_num
  rw [e] at h
  obtain ⟨n,hn⟩ := O.norm_int hv
  have nt : tr v = 1 ∨ tr v = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using t)
  have cp := charpoly v 0
  rw [u,hn] at cp
  rw [hn] at h
  rcases nt with r|r
  · rw [r] at h cp
    have h' : (27*(n:ℝ)+20)^2 = (7:ℝ)^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with g|g
    · have : 27*n + 20 = 7 := by exact_mod_cast g
      omega
    · right
      rw [show (n:ℝ) = -1 by linarith] at cp
      linarith
  · rw [r] at h cp
    have h' : (27*(n:ℝ)-20)^2 = (7:ℝ)^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with g|g
    · left
      rw [show (n:ℝ) = 1 by linarith] at cp
      linarith
    · have : 27*n - 20 = -7 := by exact_mod_cast g
      omega

end Order.Minimal
end CatLib.CyclicCubic
