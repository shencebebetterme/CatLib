/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:13:07 +08:00
-/
module

public import CatLib.Classification.RankFive.Biquadratic.Input
public import CatLib.Classification.RankFive.QuarticTrace.Fourier
public import Mathlib.Tactic.FinCases

/-!
# Fourier signs in a biquadratic field

The two nonnegative translates place the last three conjugates of
`α` in decreasing order and force signs `+, −, −` on the Fourier
coefficients. The bound on the third Fourier coefficient of `q`
follows from the one on either the second or the third.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Biquadratic
set_option maxHeartbeats 520000

export QuarticTrace (gap)

namespace Data
variable {f g r A : ℕ} {q α : Fin 4 → ℝ} (h : Data f g r A q α)

include h

theorem extremes : q 0 < q 3 := by
  obtain ⟨a,b,c⟩ := h.order
  by_contra! e
  have z (i : Fin 4) : coeff q i = 0 := by
    unfold coeff
    rw [Fin.sum_univ_four]
    fin_cases i <;> simp <;> linarith
  have pos := h.gap_pos
  rw [h.identity,z,z,z] at pos
  norm_num at pos

theorem decreasing : α 0 < α 3 ∧ α 3 < α 2 ∧ α 2 < α 1 := by
  obtain ⟨a,b,c⟩ := h.order
  have lo := h.strict (i := 3) (by decide)
  have first := h.strict (i := 1) (by decide)
  refine ⟨lo,?_,?_⟩
  · rcases c.eq_or_lt with eq|lt
    · exact h.tie eq
    obtain ⟨n,e⟩ := h.n1
    by_contra! bad
    have bad' := bad.lt_of_ne (h.distinct.ne (by decide))
    nlinarith only [e,Nat.cast_nonneg (α := ℝ) n,
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr first.le),
      mul_pos (sub_pos.mpr lt) (sub_pos.mpr bad')]
  obtain ⟨n,e⟩ := h.n3
  by_contra! bad
  nlinarith only [e,Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr bad),
    mul_pos (sub_pos.mpr h.extremes) (sub_pos.mpr lo)]

theorem signs :
    0 < coeff α 1 ∧ coeff α 1 < -coeff α 2 ∧ -coeff α 2 < -coeff α 3 ∧
    -coeff α 2 + -coeff α 3 - coeff α 1 < A := by
  obtain ⟨a,b,c⟩ := h.decreasing
  have e : 0 < -coeff α 2 := by simp only [coeff,Fin.sum_univ_four]; linarith
  have d : -coeff α 2 < -coeff α 3 := by unfold coeff; linarith
  refine ⟨?_,by simp only [coeff,Fin.sum_univ_four]; linarith,d,?_⟩
  · obtain ⟨u,v,w⟩ := h.order
    have x : 0 ≤ -coeff q 1 := by simp only [coeff,Fin.sum_univ_four]; linarith
    have y : 0 ≤ -coeff q 2 := by simp only [coeff,Fin.sum_univ_four]; linarith
    by_contra! bad
    obtain ⟨n,j⟩ := h.n3
    have eq : (-coeff q 1)*coeff α 1 - (-coeff q 2)*(-coeff α 2) = 2*n := by
      simp only [coeff,Fin.sum_univ_four]
      linear_combination 2*j
    have z := mul_nonpos_of_nonneg_of_nonpos x bad
    have ly : -coeff q 2 = 0 := by
      by_contra ne
      linarith only [eq,z,mul_pos (y.lt_of_ne (Ne.symm ne)) e,Nat.cast_nonneg (α := ℝ) n]
    have zero : coeff q 3 ≤ 0 := by simp only [coeff,Fin.sum_univ_four] at ly ⊢; linarith
    have pos := h.gap_pos
    rw [h.identity,ly,zero_mul] at pos
    linarith only [pos,z,mul_nonpos_of_nonpos_of_nonneg zero (e.trans d).le]
  · rw [← h.trace]
    simp only [coeff,Fin.sum_univ_four]
    linarith only [h.minimum]

theorem last_bound : coeff q 3 ≤ 578/1000 := by
  rcases h.second with a|a
  · have le : coeff q 3 ≤ -coeff q 2 := by
      simp only [coeff,Fin.sum_univ_four]
      linarith only [h.order.1]
    exact le.trans ((neg_le_abs _).trans a)
  exact (le_abs_self _).trans a

end Data
end CatLib.RankFive.Biquadratic
