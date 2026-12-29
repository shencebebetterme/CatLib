/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:03:13 +08:00
-/
module

public import CatLib.Classification.RankFive.QuadraticUnits

/-! # Exclusion at discriminant five

The separate bounds force the least short complement to have norm 25.
For larger unit trace, the norm inequality alone excludes a rational
pivotal codegree. See S. Palcoux, *Grothendieck rings of rank 5*, §6.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open RankFour.QuadraticConductor
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false

namespace QuadraticData
variable (d : QuadraticData 5)

private theorem remainder (lo : 4 ≤ d.g) (same : d.E.hi = d.E.lo)
    (mass : d.H.mass = 3/5) (norm : d.H.norm = 25) : False := by
  obtain ⟨n,hn,div⟩ := d.rational same
  obtain ⟨t,rfl⟩ := div
  have prod := d.e_mass same
  rw [hn,Nat.cast_mul] at prod
  have gp : (0:ℝ) < d.g := by exact_mod_cast (show 0 < d.g by omega)
  have m := d.mass
  rw [mass] at m
  have rel : 2 * d.g * t = 10 + 5 * t := by
    have real : 2 * (d.g:ℝ) * t = 10 + 5 * t := by
      field_simp at m
      linear_combination 5 * prod - (t : ℝ) * m
    exact_mod_cast real
  have t3 : t ≤ 3 := by nlinarith only [rel,Nat.mul_le_mul_right t lo]
  have forced : d.g = 5 ∧ t = 2 := by
    interval_cases t <;> norm_num at rel <;> omega
  have e10 : d.E.hi = 10 := by rw [hn,forced.1,forced.2]; norm_num
  obtain ⟨k,low,eq⟩ := d.scaled 5 same norm (by rw [forced.1])
  rw [forced.1,e10] at eq
  norm_num at eq
  have tr4 : d.A.trace + 2 * k = 8 := by
    exact_mod_cast (show (d.A.trace:ℝ) + 2*k = 8 by linarith only [eq])
  have a := d.a_trace
  have four : d.A.trace = 4 := by omega
  have discr := d.A.discriminant
  rw [four] at discr
  have bound : d.A.coeff ≤ 1 := by
    by_contra! bad
    nlinarith only [discr,Nat.pow_le_pow_left (show 2 ≤ d.A.coeff by omega) 2,
      Nat.zero_le d.A.norm]
  rw [show d.A.coeff = 1 by omega] at discr
  omega


private theorem trace_seven (lo : 4 ≤ d.g) (mass : 3/4 ≤ d.E.mass + d.H.mass)
    (fourier : d.E.gap ^ 2 + d.H.gap ^ 2 ≤ 1/5)
    (ordinary : positiveGap d.E d.A ^ 2 ≤ 1/5) (h : d.U = 7) : False := by
  obtain ⟨n,np,trace,norm,weight⟩ := d.unit_square (m := 3) (by rw [h]; decide)
  have gap := d.gap_square
  norm_num at gap
  have t : d.E.mass ≤ 2/5 := by nlinarith only [gap,ordinary]
  have lower : 7/20 ≤ d.H.mass := by linarith only [mass,t]
  have hbound : (7:ℝ) * n ≤ 60 := by
    norm_num at weight
    linarith only [weight,mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg (α:=ℝ) n)]
  have hb : 7 * n ≤ 60 := by exact_mod_cast hbound
  have dvd := d.trH
  rw [trace] at dvd
  have five : n = 5 := by omega
  rw [five] at weight norm
  norm_num at weight norm
  have wh : d.H.mass = 3/5 := by linarith only [weight]
  have hh := d.h_weight_of_trace h.ge (w := 5/9) (by norm_num)
  rw [wh] at hh
  have zero : d.E.gap = 0 := by nlinarith only [hh,fourier]
  have same : d.E.hi = d.E.lo := by
    unfold ConjugatePair.gap at zero
    simpa only [one_div,inv_inj] using (sub_eq_zero.mp zero).symm
  exact d.remainder lo same wh norm


private theorem large_five (mass : 3/4 ≤ d.E.mass + d.H.mass)
    (fourier : d.E.gap ^ 2 + d.H.gap ^ 2 ≤ 1/5)
    (ordinary : positiveGap d.E d.A ^ 2 ≤ 1/5) (h : 18 ≤ d.U) : False := by
  have hh := d.h_weight_of_trace h (w := 4/5) (by norm_num)
  have wh : d.H.mass ≤ 1/2 := by nlinarith only [hh,fourier,sq_nonneg d.E.gap]
  have min : 1/4 ≤ d.E.mass := by linarith only [mass,wh]
  by_cases eq : d.E.hi = d.E.lo
  · have t : d.E.hi ≤ 8 := by nlinarith only [d.e_mass eq,d.E.hi_pos,min]
    have val := d.e_ratio_bound eq
    have ub : d.H.mass * d.E.hi ≤ 4 :=
      (mul_le_mul wh t d.E.hi_pos.le (by norm_num)).trans (by norm_num)
    have nn := (mul_pos (mass_pos d.H) d.E.hi_pos).le
    nlinarith only [val,pow_le_pow_left₀ nn ub 2,show (18:ℝ) ≤ d.U by exact_mod_cast h]
  have sg := (d.sq_gap eq).1
  have rt : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have pn := Real.sqrt_nonneg (5:ℝ)
  have comp : d.E.mass ≤ Real.sqrt 5 * d.E.gap := by
    have sq : (Real.sqrt 5 * d.E.gap)^2 = 5*d.E.gap^2 := by
      rw [mul_pow,sq (Real.sqrt 5),rt]
    nlinarith only [sq,sg,mul_nonneg pn d.E.gap_nonneg]
  have gap := d.gap_bound
  norm_num at gap
  have lower : 8*d.E.mass ≤ 2*Real.sqrt 5 * positiveGap d.E d.A := by
    have trace := show (3:ℝ) ≤ d.A.trace by exact_mod_cast d.a_trace.1
    have e := mul_le_mul_of_nonneg_left gap pn
    have f := mul_le_mul_of_nonneg_left trace (mul_nonneg pn d.E.gap_nonneg)
    nlinarith only [e,f,comp,congrArg (fun x : ℝ => x*d.E.mass) rt]
  have upper : Real.sqrt 5 * positiveGap d.E d.A ≤ 1 := by
    have sq : (Real.sqrt 5 * positiveGap d.E d.A)^2 ≤ 1 := by
      rw [mul_pow,sq (Real.sqrt _),rt]
      linarith only [ordinary]
    nlinarith only [sq]
  have large : 1/2 ≤ d.H.mass := by linarith only [lower,upper,mass]
  nlinarith only [large,fourier,hh,sg,min]


include d in
theorem no_five : False := by
  have lo := d.four_le (Or.inl rfl)
  have total := d.total_le (by decide) lo
  obtain ⟨a,b⟩ := d.odd_bounds (by decide)
  norm_num at total a b
  have mass : 3 / 4 ≤ d.E.mass + d.H.mass := by linarith only [total]
  rcases d.five_trace with h|h
  · exact d.trace_seven lo mass b a h
  · exact d.large_five mass b a h

end QuadraticData
end CatLib.RankFive
