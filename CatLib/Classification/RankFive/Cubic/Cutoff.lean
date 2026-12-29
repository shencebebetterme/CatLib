/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:56:30 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Spectrum
public import Mathlib.Analysis.Real.Sqrt

/-! # Indicator constraints and the upper bounds for the cubic spectrum

Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§13.2, pp. 24–25. Here the integral search also includes the (3,4)
case. The four bounds follow from explicit rational comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CyclicCubic Census
set_option maxHeartbeats 900000

/-- The trace of the normalized second indicator, including its
congruence conditions at the small complementary codegrees. -/
structure Indicator (r t : ℕ) (Q : ℝ) : Prop where
  lower : 2*|1 - ((r:ℝ)⁻¹ + (t:ℝ)⁻¹) - 3/5| + 1/5 ≤ Q
  odd : Odd r → Odd t → Q = 1 - ((r:ℝ)⁻¹ + (t:ℝ)⁻¹)
  mixed : r = 3 → t = 4 ∨ t = 6 → ∃ k : ℤ, Q = 2/3 + 2*k/t

variable {r t : ℕ} {Q : ℝ}

theorem Indicator.three (h : Indicator r t Q) : ¬ (r = 3 ∧ t = 3) := by
  rintro ⟨rfl,rfl⟩
  have v := h.odd (by decide) (by decide)
  have w := h.lower
  norm_num [v] at w

theorem Indicator.even (h : Indicator r t Q) (hr : r = 3) (ht : t = 4 ∨ t = 6) :
    2/3 ≤ Q := by
  obtain ⟨k,hk⟩ := h.mixed hr ht
  have w := h.lower
  subst r
  rcases ht with rfl|rfl <;> norm_num at w hk <;> by_contra! low <;>
    have g : (k : ℝ) < 0 := by linarith
  all_goals
    have v : k < 0 := by exact_mod_cast g
    have z : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith

private theorem cutoff {x j l c : ℝ} (H a b : ℝ)
    (low : l ≤ 2*j + 9*x⁻¹ + 6*Real.sqrt x⁻¹) (norm : c*j^2 ≤ 3)
    (cp : 0 < c) (hp : 0 < H) (ap : 0 ≤ a) (bp : 0 ≤ b)
    (asq : H⁻¹ ≤ a^2) (bsq : 3 ≤ c*b^2) (test : 2*b + 9*H⁻¹ + 6*a < l) : x ≤ H := by
  by_contra! high
  have hi := one_div_le_one_div_of_le hp high.le
  rw [one_div,one_div] at hi
  have ht := Real.sqrt_le_iff.mpr ⟨ap,hi.trans asq⟩
  have hj : j ≤ b := by
    have he := (mul_le_mul_iff_right₀ cp).mp (norm.trans bsq)
    nlinarith
  linarith

namespace Orbit
variable (P : Orbit r t)
local notation "S" => tr P.values⁻¹

private theorem lower34 (h : Indicator r t Q) (hr : r = 3) (ht : t = 4) :
    3/2 ≤ 2*S + Q := by
  have he := h.even hr (.inl ht)
  have v := P.reciprocal
  subst r t
  norm_num at v
  linarith

private theorem lower (h : Indicator r t Q) :
    7/5 ≤ 2*S + Q ∧ 4*S - 1 ≤ 2*S + Q := by
  have e : S = 1 - ((r : ℝ)⁻¹ + (t : ℝ)⁻¹) := by linarith [P.reciprocal]
  have v := h.lower
  rw [← e] at v
  constructor <;> linarith [le_abs_self (S - 3/5),neg_le_abs (S - 3/5)]

private theorem strong (h : Indicator r t Q)
    (e : (r = 3 ∧ (t = 6 ∨ t = 9)) ∨ (r = 5 ∧ t = 5) ∨ 2*Nat.lcm r t ≤ 3*mass r t) :
    5/3 ≤ 2*S + Q := by
  rcases e with ⟨u,v|v⟩|⟨u,v⟩|b
  · have he := h.even u (.inr v)
    have w := P.reciprocal
    subst r t
    norm_num at w
    linarith
  · subst r t
    have z := h.odd (by decide) (by decide)
    have w := P.reciprocal
    norm_num at z w
    linarith
  · subst r t
    have z := h.odd (by decide) (by decide)
    have w := P.reciprocal
    norm_num at z w
    linarith
  · have c : 2*(Nat.lcm r t:ℝ) ≤ 3*mass r t := by exact_mod_cast b
    rw [← P.mass_eq,← mul_assoc] at c
    have v := (mul_le_mul_iff_left₀ (show 0 < (Nat.lcm r t:ℝ) by exact_mod_cast P.rows.period_pos)).mp c
    linarith [(P.lower h).2]

private theorem medium (h : Indicator r t Q)
    (e : (r = 3 ∧ t = 4) ∨ 5*Nat.lcm r t ≤ 8*mass r t) : 3/2 ≤ 2*S + Q := by
  rcases e with ⟨u,v⟩|b
  · exact P.lower34 h u v
  · have c : 5*(Nat.lcm r t:ℝ) ≤ 8*mass r t := by exact_mod_cast b
    rw [← P.mass_eq,← mul_assoc] at c
    have v := (mul_le_mul_iff_left₀ (show 0 < (Nat.lcm r t:ℝ) by exact_mod_cast P.rows.period_pos)).mp c
    linarith [(P.lower h).2]

/-- The four rational cutoffs. -/
theorem estimates {m j : ℝ} (h : Indicator r t Q)
    (top : 2*S + Q ≤ 2*j + 9*(P.values 0)⁻¹ + 6*Real.sqrt (P.values 0)⁻¹)
    (ordinary : 7 * spread P.values⁻¹ ≤ 1)
    (joint : 7*j^2 ≤ 3)
    (nine : m = 9 → 9 * spread P.values⁻¹ ≤ 1 ∧ (21 * spread P.values⁻¹ ≤ 1 ∨ 9*j^2 ≤ 3)) :
    P.Estimates m := by
  refine ⟨?_,ordinary,fun w => ?_⟩
  · unfold cap
    split
    · next e =>
        norm_num
        apply cutoff 340 (5424/100000) (65466/100000) ((P.strong h e).trans top) joint <;> norm_num
    · split
      · next e =>
          norm_num
          apply cutoff 1100 (3016/100000) (65466/100000) ((P.medium h e).trans top) joint <;> norm_num
      · norm_num
        apply cutoff 4700 (1459/100000) (65466/100000) ((P.lower h).1.trans top) joint <;> norm_num
  · obtain ⟨u,v⟩ := nine w
    refine ⟨u,fun hr ht => v.imp_right fun a => ?_⟩
    apply cutoff 360 (5271/100000) (57736/100000) ((P.lower34 h hr ht).trans top) a <;> norm_num

end Orbit

end CatLib.RankFive.Cubic
