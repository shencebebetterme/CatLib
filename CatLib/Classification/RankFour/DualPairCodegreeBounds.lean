/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:49:43 +08:00
-/
module

public import Mathlib.Tactic

/-! # Quadratic codegrees of the non-self-dual signed ring

Lemma 3.8 compares reciprocal masses with the norm ratio. Lemma 4.3
then bounds the repeated signed codegree using the integral coordinates
of the pair of nonreal characters.
-/

@[expose] public section
namespace CatLib.RankFour

/-- The strict inequality of (3.6) follows by comparing the quadratic trace
at E and at D on the increasing side of its minimum. -/
theorem reciprocal_mass_lt (D D' E E' k : ℝ) (hD' : 0 < D') (hE' : 0 < E')
    (order : E' ≤ E) (h : E < D) (norm : E*E' = k*(D*D')) :
    k*(1/E+1/E') < (1/D+1/D')+(k-1)/D := by
  have hE : 0 < E := hE'.trans_le order
  have hD : 0 < D := hE.trans h
  have kE : k/E = E'/(D*D') := by field_simp; linarith only [norm]
  have kE' : k/E' = E/(D*D') := by field_simp; linarith only [norm]
  have R : (1/D+1/D')+(k-1)/D = (D+k*D')/(D*D') := by field_simp; ring
  simp only [mul_add, mul_one_div, kE, kE', R, ← add_div]
  apply (div_lt_div_iff_of_pos_right (mul_pos hD hD')).mpr
  apply lt_of_mul_lt_mul_right _ hD.le
  nlinarith only [norm, mul_pos (sub_pos.mpr h) (sub_pos.mpr (order.trans_lt h))]

/-- If the quadratic ratio has unit norm, the lower bound three on the
trace of its inverse gives the second inequality of (3.6). -/
theorem reciprocal_mass_unit_le (D D' E E' : ℝ) (hE' : 0 < E')
    (order : E' ≤ E) (h : E < D) (norm : E*E' = D*D')
    (trace : 3 ≤ D/E+E/D) : 1/E+1/E' ≤ 2*(1/D+1/D')/3 := by
  let s := D/E
  have hE : 0 < E := hE'.trans_le order
  have hD : 0 < D := hE.trans h
  have hs : 1 < s := (one_lt_div hE).mpr h
  have pos : 0 < s := zero_lt_one.trans hs
  have Dval : D = s*E := (div_mul_cancel₀ _ hE.ne').symm
  have D'val : D' = E'/s := by
    apply (eq_div_iff pos.ne').mpr
    apply (mul_right_cancel₀ hE.ne')
    calc
      _ = D*D' := by rw [Dval]; ring
      _ = _ := by linarith only [norm]
  have tr : 3*s ≤ s^2+1 := by
    have z : 3 ≤ s+1/s := by simpa [s] using trace
    have z' := mul_le_mul_of_nonneg_right z pos.le
    rw [add_mul, one_div, inv_mul_cancel₀ pos.ne', ← sq] at z'
    exact z'
  rw [Dval, D'val]
  field_simp [hE.ne', hE'.ne', pos.ne']
  nlinarith only [mul_nonneg (sub_nonneg.mpr order) (mul_nonneg (sub_nonneg.mpr hs.le) (by linarith : 0 ≤ s+1)),
    mul_le_mul_of_nonneg_right tr (add_nonneg hE.le hE'.le)]

private theorem nonreal_codegree_ne_five (a t : ℤ) (par : a%2 ≠ t%2) :
    2+a^2+2*t^2 ≠ 5 := by
  intro eq
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> by_contra! h
    · have := mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) (show 2 ≤ -a by omega)
      nlinarith only [this,eq,sq_nonneg t]
    · have := mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) (show 2 ≤ a by omega)
      nlinarith only [this,eq,sq_nonneg t]
  have ht : -1 ≤ t ∧ t ≤ 1 := by
    constructor <;> by_contra! h
    · have := mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) (show 2 ≤ -t by omega)
      nlinarith only [this,eq,sq_nonneg a]
    · have := mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) (show 2 ≤ t by omega)
      nlinarith only [this,eq,sq_nonneg a]
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := ht
  interval_cases a <;> interval_cases t <;> norm_num at *

/-- Lemma 4.3. The repeated signed codegree is three or four, and norm
ratio two is possible only at codegree three. -/
theorem dualPair_codegree_bounds (D D' E E' : ℝ) (k f g : ℕ)
    (hD : 4 ≤ D) (hD' : 1 < D') (hE' : 1 < E') (order : E' ≤ E) (h : E < D)
    (hk : 0 < k) (hf : 3 ≤ f) (hg : 3 ≤ g) (fD : (f : ℝ) ≤ D)
    (norm : E*E' = k*(D*D'))
    (recip : 1/D+1/D' = 1-2/(f : ℝ)) (signed : 1/E+1/E' = 1-2/(g : ℝ))
    (unitTrace : k = 1 → 3 ≤ D/E+E/D)
    (a t : ℤ) (codegree : (g : ℤ) = 2+a^2+2*t^2) (par : a%2 ≠ t%2) :
    (k = 1 ∨ k = 2) ∧ (g = 3 ∨ g = 4) ∧ (k = 2 → g = 3) := by
  have hd : 0 < D := by linarith
  have ff : 0 < (f : ℝ) := by positivity
  have gg : 0 < (g : ℝ) := by positivity
  have low : 1/3 ≤ 1-2/(g : ℝ) := by
    have := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 3)
      (show (3:ℝ) ≤ g by exact_mod_cast hg))
    linarith only [this]
  have hlt := reciprocal_mass_lt D D' E E' k (by linarith) (by linarith) order h norm
  rw [recip,signed] at hlt
  have fsmall := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ff fD
  have mass : (k : ℝ)*(1-2/(g : ℝ)) < 1+((k : ℝ)-3)/D := by
    simp only [div_eq_mul_inv] at fsmall hlt ⊢
    linarith only [hlt, fsmall]
  have ku : k ≤ 2 := by
    by_contra! big
    have kb : 3 ≤ (k : ℝ) := by exact_mod_cast big
    have est := div_le_div_of_nonneg_left (sub_nonneg.mpr kb) (by norm_num : (0:ℝ)<4) hD
    nlinarith only [mass, mul_le_mul_of_nonneg_left low (show 0 ≤ (k : ℝ) by positivity),est,kb]
  have two (eq : k = 2) : g = 3 := by
    by_contra ne
    have top : 1/2 ≤ 1-2/(g : ℝ) := by
      have := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 4)
        (show (4:ℝ) ≤ g by exact_mod_cast (show 4 ≤ g by omega))
      linarith only [this]
    rw [eq] at mass
    norm_num at mass
    linarith only [mass, top, div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hd]
  have gglt : g < 6 := by
    rcases (show k = 1 ∨ k = 2 by omega) with eq|eq
    · have unitNorm : E*E' = D*D' := by simpa [eq] using norm
      have m := reciprocal_mass_unit_le D D' E E' (by linarith) order h unitNorm (unitTrace eq)
      rw [recip,signed] at m
      by_contra! six
      have := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ)<6)
        (show (6:ℝ) ≤ g by exact_mod_cast six)
      linarith only [this,m,div_pos (by norm_num : (0:ℝ)<2) ff]
    · have := two eq
      omega
  have ne : g ≠ 5 := fun eq => nonreal_codegree_ne_five a t par (by simpa [eq] using codegree.symm)
  exact ⟨by omega, by omega, two⟩

end CatLib.RankFour
