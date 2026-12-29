/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:14:50 +08:00
-/
module

public import CatLib.Classification.RankFive.Biquadratic.Spectrum

/-!
# A uniform cutoff for the signed codegree and the trace

The difference of two consecutive squared Fourier magnitudes is a
positive multiple of `4g`. Together with the gap inequality this leaves
`g = 4, 5, 6`. All three values are treated directly, so no information
on ramification at odd primes is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Biquadratic
set_option maxHeartbeats 600000

variable {f g r A u v w : ℕ} {a b c : ℝ} {q α : Fin 4 → ℝ}

namespace Spectrum
variable (e : Spectrum f g r A u v w a b c)

include e

theorem ordered : u < v ∧ v < w ∧ w < A^2 := by
  have l := e.pos
  have m := e.ab
  have n := e.bc
  have t := e.trace
  have i : (u : ℝ) < v := by rw [← e.au,← e.bv]; nlinarith
  have j : (v : ℝ) < w := by rw [← e.bv,← e.cw]; nlinarith
  have k : (w : ℝ) < (A : ℝ)^2 := by rw [← e.cw]; nlinarith
  exact_mod_cast (show (u : ℝ) < v ∧ (v : ℝ) < w ∧ (w : ℝ) < (A : ℝ)^2 from ⟨i,j,k⟩)

theorem product_gap : (A : ℝ) * gap f g A < 708/1000 * ((A : ℝ)^2 - 4*g) := by
  have congr : u ≡ v [MOD 4*g] := Nat.ModEq.add_right_cancel' _
    (e.squares.left.trans e.squares.middle.symm)
  have lt := e.ordered.1
  have step := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) ((Nat.modEq_iff_dvd' lt.le).mp congr)
  have delta : 4*(g : ℝ) ≤ b^2-a^2 := by
    rw [e.au,e.bv,← Nat.cast_sub lt.le]
    exact_mod_cast step
  have m := e.ab
  have n := e.bc
  have t := e.trace
  have pos : 0 < (A : ℝ) := by linarith [e.pos]
  have sep : 4*(g : ℝ) < 2*A*(b-a) := by
    nlinarith only [delta,mul_pos (show 0 < 2*(A : ℝ)-b-a by linarith) (sub_pos.mpr m)]
  have top : gap f g A ≤ 708/1000*(a+c-b) := by linarith only [e.bound,n]
  nlinarith only [sep,mul_lt_mul_of_pos_left t pos,mul_le_mul_of_nonneg_left top pos.le]

end Spectrum

namespace Data
variable (h : Data f g r A q α)
include h

theorem growth (e : Spectrum f g r A u v w a b c) :
    (73*(g : ℝ)-250)*A^2 - 1000*(g-1 : ℝ)*A + 708*g^2 < 0 := by
  have gp : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by have := h.g_low; omega)
  have eq := h.mass_gap
  have lt := mul_lt_mul_of_pos_left e.product_gap gp
  have one : (1 : ℝ) ≤ r := by exact_mod_cast h.pos
  linear_combination 250*lt - 250*A*eq + 1000*A*one

theorem cutoff (e : Spectrum f g r A u v w a b c) :
    f = g ∧ r = 1 ∧ (g = 4 ∧ A < 68 ∨ g = 5 ∧ A < 34 ∨ g = 6 ∧ A < 22) := by
  have growth := h.growth e
  have hi : g < 7 := by
    by_contra! le
    have k : (7 : ℝ) ≤ g := by exact_mod_cast le
    have p := sub_nonneg.mpr k
    have d : 250000*((g : ℝ)-1)^2 ≤ 708*g^2*(73*(g : ℝ)-250) := by
      nlinarith only [p,sq_nonneg ((g : ℝ)-7),pow_nonneg p 3]
    have prod := mul_neg_of_pos_of_neg (show 0 < 73*(g : ℝ)-250 by linarith) growth
    nlinarith only [prod,d,sq_nonneg ((73*(g : ℝ)-250)*A-500*(g-1 : ℝ))]
  have low := h.low
  have eq := h.prod
  have rp := h.pos
  have one : r = 1 := by nlinarith
  rw [one,mul_one] at eq
  refine ⟨eq.symm,one,?_⟩
  have c : g = 4 ∨ g = 5 ∨ g = 6 := by omega
  rcases c with k|k|k <;> rw [k] at growth ⊢ <;> norm_num at growth ⊢
  · by_contra! e
    have ge : (68 : ℝ) ≤ A := by exact_mod_cast e
    nlinarith
  · by_contra! e
    have ge : (34 : ℝ) ≤ A := by exact_mod_cast e
    nlinarith
  · by_contra! e
    have ge : (22 : ℝ) ≤ A := by exact_mod_cast e
    nlinarith

end Data
end CatLib.RankFive.Biquadratic
