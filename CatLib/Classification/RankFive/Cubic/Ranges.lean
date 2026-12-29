/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:41:25 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Census

/-! # Integer bounds for the normalized cubic -/

@[expose] public section
namespace CatLib.RankFive.Cubic.Census

theorem cap_bounds (r t : ℕ) : 340 ≤ cap r t ∧ cap r t ≤ 4700 := by
  unfold cap
  split_ifs <;> decide

/-- Restrictions on the two codegrees remaining outside the Perron orbit. -/
structure Complement (r t : ℕ) : Prop where
  low : 3 ≤ r
  ord : r ≤ t
  three : ¬ (r = 3 ∧ t = 3)
  four : ¬ (r = 4 ∧ t = 4)

variable {r t : ℕ} (h : Complement r t)
include h

theorem Complement.period_pos : 0 < Nat.lcm r t :=
  Nat.lcm_pos (by linarith [h.low]) (by linarith [h.low,h.ord])

theorem Complement.bounds : 5 * Nat.lcm r t ≤ 12 * mass r t ∧ mass r t ≤ Nat.lcm r t := by
  have hr := h.low
  have ht : 4 ≤ t := by have := h.three; have := h.ord; omega
  have v := Nat.mul_le_mul_left (Nat.lcm r t / r) hr
  have w := Nat.mul_le_mul_left (Nat.lcm r t / t) ht
  rw [Nat.div_mul_cancel (Nat.dvd_lcm_left _ _)] at v
  rw [Nat.div_mul_cancel (Nat.dvd_lcm_right _ _)] at w
  unfold mass
  omega

omit h in
theorem ranges {ℓ z a n H : ℕ} (lp : 0 < ℓ) (np : 0 < n)
    (hb : 340 ≤ H ∧ H ≤ 4700) (zb : 5*ℓ ≤ 12*z ∧ z ≤ ℓ)
    (total : a*ℓ ≤ 3*H) (large : a*ℓ*H ≤ H^2 + n*z*ℓ^2) (real : 3*a ≤ z^2*n)
    (fourier : 7*z^2*n ≤ ℓ^2*n + 21*a) :
    ℓ ≤ 112 ∧ n ≤ nMax ℓ z H ∧ aMin ℓ z n ≤ a ∧ a ≤ aMax ℓ z H n := by
  have base : 31*ℓ^2 ≤ 144 * gap ℓ z := by
    have x := Nat.pow_le_pow_left zb.1 2
    have y : ℓ^2 ≤ 7*z^2 := by nlinarith
    unfold gap
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    nlinarith
  have ng : n * gap ℓ z ≤ 21*a := by
    unfold gap
    rw [Nat.mul_sub]
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith
  have lower : gap ℓ z ≤ 21*a := (Nat.le_mul_of_pos_left _ np).trans ng
  have pos : 21*ℓ^2 < gap ℓ z*H := by
    have v := Nat.mul_le_mul_left (gap ℓ z) hb.1
    nlinarith [Nat.pow_pos lp (n := 2)]
  have denom : 0 < ℓ * gap ℓ z * H - 21*z*ℓ^2 := by
    apply Nat.sub_pos_of_lt
    nlinarith [Nat.mul_lt_mul_of_pos_left pos lp,Nat.mul_le_mul_right (ℓ^2) zb.2]
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! high
    have bound : 31*ℓ^3 ≤ 144*21*(3*4700) := by
      nlinarith [Nat.mul_le_mul_right ℓ base,Nat.mul_le_mul_right ℓ lower,hb.2]
    have x := Nat.pow_le_pow_left (show 113 ≤ ℓ by omega) 3
    omega
  · apply (Nat.le_div_iff_mul_le denom).mpr
    rw [Nat.mul_sub]
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith [Nat.mul_le_mul_right (ℓ*H) ng]
  · unfold aMin
    omega
  · unfold aMax
    apply le_min
    · apply (Nat.le_div_iff_mul_le (by have := hb.1; positivity)).mpr
      rwa [mul_comm H ℓ,← Nat.mul_assoc]
    · exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by rwa [mul_comm])

end CatLib.RankFive.Cubic.Census
