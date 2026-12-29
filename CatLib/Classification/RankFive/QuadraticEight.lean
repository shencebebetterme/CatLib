/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:04:23 +08:00
-/
module

public import CatLib.Classification.RankFive.QuadraticUnits

/-! # Exclusion at discriminant eight

The square order discriminant forces the short rational branch into
a much longer Pell interval. The Fourier gap is then strictly positive
beyond the conductor bound. See S. Palcoux, *Grothendieck rings of
rank 5*, §6.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open RankFour.QuadraticConductor
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false

namespace QuadraticData
variable (d : QuadraticData 8)
include d

private theorem gap_eight (ne : d.E.hi ≠ d.E.lo) :
    16*d.E.mass^2 ≤ 2*positiveGap d.E d.A ^ 2 := by
  have lo : 4 ≤ d.A.trace := by
    have h := d.A.discriminant
    by_contra! bad
    nlinarith only [h,d.A.norm_pos,Nat.pow_le_pow_left d.a_trace.2 2,
      Nat.pow_le_pow_left (show d.A.trace ≤ 3 by omega) 2]
  have rt : (Real.sqrt 8)^2 = 8 := Real.sq_sqrt (by norm_num)
  have t : d.E.mass * Real.sqrt 8 ≤ 4 * d.E.gap := by
    have h : (d.E.mass * Real.sqrt 8)^2 = 8*d.E.mass^2 := by rw [mul_pow,rt,mul_comm]
    nlinarith only [h,(d.sq_gap ne).2 rfl,d.E.gap_nonneg]
  have gap := d.gap_bound
  norm_num at gap
  have h : d.E.mass * Real.sqrt 8 ≤ positiveGap d.E d.A := by
    linarith only [gap,t,mul_le_mul_of_nonneg_left
      (show (4:ℝ) ≤ d.A.trace by exact_mod_cast lo) d.E.gap_nonneg]
  have v := pow_le_pow_left₀ (mul_nonneg (mass_pos d.E).le (Real.sqrt_nonneg _)) h 2
  rw [mul_pow,rt] at v
  linarith only [v]


private theorem trace_thirty_four (mass : d.E.mass + d.H.mass = 3/4)
    (h : d.U = 34) : False := by
  obtain ⟨n,np,trace,norm,weight⟩ := d.unit_square (m := 6) (by rw [h]; decide)
  norm_num at weight
  have dvd := d.trH
  rw [trace] at dvd
  have small : d.H.mass < 3/4 := by linarith only [mass,mass_pos d.E]
  have nl : 8 < (n:ℝ) := by
    linarith only [weight,mul_lt_mul_of_pos_right small (show (0:ℝ) < n by exact_mod_cast np)]
  have bound : 12 ≤ n := by
    have : 8 < n := by exact_mod_cast nl
    omega
  have half : d.H.mass ≤ 1/2 := by
    linarith only [weight,mul_le_mul_of_nonneg_left
      (show (12:ℝ) ≤ n by exact_mod_cast bound) (mass_pos d.H).le]
  have quarter : 1/4 ≤ d.E.mass := by linarith only [mass,half]
  by_cases eq : d.E.hi = d.E.lo
  · have ub : d.E.hi ≤ 8 := by nlinarith only [d.e_mass eq,d.E.hi_pos,quarter]
    have hn : (12:ℝ)^2 ≤ d.E.norm := by
      exact_mod_cast (Nat.pow_le_pow_left bound 2).trans (norm ▸ d.divides)
    rw [d.e_norm eq] at hn
    nlinarith only [d.E.hi_pos,hn,ub]
  have com := d.combined
  norm_num at com
  nlinarith only [d.gap_eight eq,com,quarter,sq_nonneg d.E.gap,sq_nonneg d.H.gap]

private theorem long_eight (mass : d.E.mass + d.H.mass = 3/4)
    (h : 198 ≤ d.U) : False := by
  by_cases eq : d.E.hi = d.E.lo
  · have trace := d.eight_square_trace eq h
    have wt := d.h_weight_of_trace trace (w := 288/289) (by norm_num)
    have ratio := d.e_ratio_bound eq
    have hw : 34 ≤ d.H.mass * d.E.hi := by
      nlinarith only [mul_pos (mass_pos d.H) d.E.hi_pos,ratio,
        show (1154:ℝ) ≤ d.U by exact_mod_cast trace]
    have e : 48 ≤ d.E.hi := by
      linarith only [congrArg (· * d.E.hi) mass,d.e_mass eq,hw]
    have low : 17/24 ≤ d.H.mass := by
      linarith only [d.e_mass eq,mass,mul_le_mul_of_nonneg_left e (mass_pos d.E).le]
    have com := d.combined
    norm_num at com
    have gap := d.gap_square
    norm_num at gap
    nlinarith only [com,gap,wt,low,sq_nonneg d.E.gap,pow_pos (mass_pos d.E) 2]
  have wt := d.h_weight_of_trace h (w := 49/50) (by norm_num)
  have t := d.cutoff (by norm_num) (by norm_num) (by norm_num) mass.ge (d.gap_eight eq) wt
  norm_num at t

theorem no_eight : False := by
  have mass := d.mass
  rw [d.g_of_eight rfl] at mass
  norm_num at mass
  have v : d.E.mass + d.H.mass = 3/4 := by linarith only [mass]
  rcases d.eight_trace with h|h
  · exact d.trace_thirty_four v h
  · exact d.long_eight v h

end QuadraticData
end CatLib.RankFive
