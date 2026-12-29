/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:02:00 +08:00
-/
module

public import CatLib.Classification.RankFive.QuadraticCutoff
import Mathlib.Data.Nat.Sqrt

/-! # Short unit traces for the remaining quadratic discriminants

The Pell equation reduces the few small intervals to exact integer
square-root tests. This avoids choosing a generator of the full unit
group in S. Palcoux, *Grothendieck rings of rank 5*, §6.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open RankFour.QuadraticConductor
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false

namespace QuadraticData

variable {c : ℕ} (d : QuadraticData c)

theorem unit_square {m : ℕ} (h : d.U + 2 = m ^ 2) :
    ∃ n : ℕ, 0 < n ∧ d.H.trace = m * n ∧ d.H.norm = n ^ 2 ∧ d.H.mass * n = m := by
  have h0 := trace_sq d.H d.hUnit
  rw [h] at h0
  obtain ⟨n,hn⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show m^2 ∣ d.H.trace^2 by rw [h0]; exact dvd_mul_right _ _)
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro eq; rw [eq] at h; simp at h)
  rw [hn,mul_pow] at h0
  have norm := (Nat.eq_of_mul_eq_mul_left (pow_pos mp 2) h0).symm
  have np : 0 < n := by
    have p := d.H.norm_pos
    rw [norm] at p
    exact Nat.pos_of_ne_zero (by intro eq; simp [eq] at p)
  refine ⟨n,np,hn,norm,?_⟩
  have t := d.H.mass_norm
  rw [hn,norm,Nat.cast_mul,Nat.cast_pow] at t
  exact mul_right_cancel₀ (by exact_mod_cast np.ne' : (n:ℝ) ≠ 0)
    (by linear_combination t)

theorem square_trace_of_rational (same : d.E.hi = d.E.lo) (four : d.g = 4) :
    IsSquare (d.U + 2) := by
  obtain ⟨n,hn,_⟩ := d.rational same
  have norm : d.E.norm = n ^ 2 := by
    exact_mod_cast (d.e_norm same).trans (congrArg (· ^ 2) hn)
  obtain ⟨t,ht⟩ := d.det
  rw [four,norm] at ht
  have tp : 0 < t := by
    by_contra! zero
    have ten := d.E.norm_pos
    rw [norm] at ten
    have hn := d.H.norm_pos
    have v := Nat.mul_pos (Nat.mul_pos (show 0 < 4 by decide) ten) hn
    rw [← ht,show t = 0 by omega] at v
    simp at v
  have id : (d.H.trace * 2 * n)^2 = (d.U+2)*t^2 := by
    rw [mul_pow,mul_pow,trace_sq d.H d.hUnit,ht]
    ring
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(d.H.trace * 2 * n : ℕ)/(t:ℚ),?_⟩
  rw [← sq,div_pow,eq_div_iff (by positivity)]
  exact_mod_cast id.symm


theorem five_trace (d : QuadraticData 5) : d.U = 7 ∨ 18 ≤ d.U := by
  have weight := (unit_weights d.trace d.coeff d.pell d.short).2.1 rfl
  have lo : 7 ≤ d.U := by
    rw [le_div_iff₀ (by positivity)] at weight
    exact_mod_cast (show (7 : ℝ) ≤ d.U by linarith only [weight])
  by_cases h : 18 ≤ d.U
  · exact Or.inr h
  left
  have v : d.V < 8 := by
    by_contra! t
    nlinarith only [d.pell,Nat.pow_le_pow_left t 2,
      Nat.pow_le_pow_left (show d.U ≤ 17 by omega) 2]
  have check : ∀ i : Fin 8, 7 ≤ Nat.sqrt (4+5*i.val^2) → (Nat.sqrt (4+5*i.val^2))^2 = 4+5*i.val^2 →
      Nat.sqrt (4+5*i.val^2) = 7 := by decide +kernel
  have a := check ⟨d.V,v⟩
  simp only [← d.pell,Nat.sqrt_eq'] at a
  exact a lo trivial

theorem eight_trace (d : QuadraticData 8) : d.U = 34 ∨ 198 ≤ d.U := by
  have weight := (unit_weights d.trace d.coeff d.pell d.short).2.2.1 rfl
  have lo : 34 ≤ d.U := by
    rw [le_div_iff₀ (by positivity)] at weight
    exact_mod_cast (show (34:ℝ) ≤ d.U by linarith only [weight])
  by_cases h : 198 ≤ d.U
  · exact Or.inr h
  left
  have v : d.V < 70 := by
    by_contra! t
    nlinarith only [d.pell,Nat.pow_le_pow_left t 2,
      Nat.pow_le_pow_left (show d.U ≤ 197 by omega) 2]
  have check : ∀ i : Fin 70, 34 ≤ Nat.sqrt (4+8*i.val^2) →
      (Nat.sqrt (4+8*i.val^2))^2 = 4+8*i.val^2 → Nat.sqrt (4+8*i.val^2) = 34 :=
    by decide +kernel
  have a := check ⟨d.V,v⟩
  simp only [← d.pell,Nat.sqrt_eq'] at a
  exact a lo trivial


theorem eight_square_trace (d : QuadraticData 8) (same : d.E.hi = d.E.lo)
    (lo : 198 ≤ d.U) : 1154 ≤ d.U := by
  obtain ⟨n,hn⟩ := d.square_trace_of_rational same (d.g_of_eight rfl)
  by_contra! bad
  have np : 15 ≤ n := by
    by_contra! h
    nlinarith only [hn,lo,Nat.mul_self_le_mul_self (show n ≤ 14 by omega)]
  have hi : n < 34 := by
    by_contra! h
    nlinarith only [hn,bad,Nat.mul_self_le_mul_self h]
  let rad (x : ℕ) := ((x^2 - 2)^2 - 4) / 8
  have check : ∀ i : Fin 34, 15 ≤ i.val →
      4 + 8*(Nat.sqrt (rad i.val))^2 ≠ (i.val^2 - 2)^2 := by
    unfold rad
    decide +kernel
  have eq : n^2 - 2 = d.U := by rw [sq,← hn]; omega
  have vr : rad n = d.V^2 := by
    unfold rad
    rw [eq,d.pell,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
  exact check ⟨n,hi⟩ np (by
    change 4 + 8*(Nat.sqrt (rad n))^2 = (n^2 - 2)^2
    rw [eq,vr,Nat.sqrt_eq',d.pell])

end QuadraticData
end CatLib.RankFive
