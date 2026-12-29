/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:24:40 +08:00
-/
module

public import CatLib.Classification.RankFive.CyclicQuartic.Input
public import CatLib.Classification.RankFive.QuarticTrace.Fourier

/-!
# The cyclic pair inequalities

After orienting the cycle the first translate compares the opposite
dimension with the smaller adjacent one. The second translate fixes the
sign of the difference of the adjacent reciprocal dimensions, and gives
the integer correction in (6.5). See S. Palcoux, *Grothendieck rings
of complex fusion categories: rank 5*, hexagon:2611.00986v3, §6.3,
pp. 12–13.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.CyclicQuartic
open QuarticTrace
set_option maxHeartbeats 620000

private theorem cyclic_cases {a b c l m n s L v w A B : ℝ}
    (orient : c < a) (bp : 0 < b) (cp : 0 < c) (ne : b ≠ c)
    (l0 : 0 ≤ l) (m0 : 0 ≤ m) (s0 : 0 ≤ s)
    (first : 0 ≤ l*(b-a)+m*(c-b)-n*c)
    (second : (a-c)*(n-l)-b*m = s)
    (wt : w = b-a-c) (vt : v = m-l-n)
    (tr : a+b+c < A) (eq : L = -w*v+2*s) (pos : 0 < L)
    (faithful : m^2+(n-l)^2 ≤ 1/4) (adjacent : m+(n-l) ≤ B) :
    (0 < w ∧ v ≤ 0 ∧ 4*s+w < A) ∨ (w < 0 ∧ L < B*(-w)) := by
  have j : 0 ≤ n-l := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr orient)
    linarith only [second,s0,mul_nonneg bp.le m0]
  have s_le : s ≤ (a-c)*(n-l) := by linarith only [second,mul_nonneg bp.le m0]
  rcases ne.lt_or_gt with bc | cb
  · right
    have wn : w < 0 := by linarith
    have jp : 0 < n-l := by
      by_contra! bad
      have z : n-l = 0 := le_antisymm bad j
      rw [z,mul_zero] at second
      have mz : m = 0 := by
        by_contra nz
        linarith only [second,s0,mul_pos bp (lt_of_le_of_ne m0 (Ne.symm nz))]
      rw [mz,mul_zero] at second
      have neg : v ≤ 0 := by linarith only [vt,z,l0,mz]
      linarith only [pos,eq,second,mul_nonneg_of_nonpos_of_nonpos wn.le neg]
    have lt : s < (-w)*(n-l) := s_le.trans_lt
      (mul_lt_mul_of_pos_right (by linarith) jp)
    have le : v + 2*(n-l) ≤ B := by linarith only [vt,l0,adjacent]
    exact ⟨wn,by nlinarith only [eq,lt,mul_le_mul_of_nonneg_left le (neg_nonneg.mpr wn.le)]⟩
  left
  have ml : m ≤ l := by
    by_contra! lt
    nlinarith only [first,mul_pos (sub_pos.mpr lt) (sub_pos.mpr cb),
      mul_nonneg l0 (cp.trans orient).le,mul_nonneg j cp.le]
  have neg : v ≤ 0 := by linarith only [ml,vt,l0,j]
  have wp : 0 < w := by
    by_contra! bad
    have bound : 0 ≤ l*w - m*(b-c) - (n-l)*c := by
      rw [wt]
      linarith only [first]
    have z : n-l = 0 := by
      by_contra nz
      linarith only [bound,mul_nonpos_of_nonneg_of_nonpos l0 bad,
        mul_nonneg m0 (sub_nonneg.mpr cb.le),mul_pos (lt_of_le_of_ne j (Ne.symm nz)) cp]
    rw [z,mul_zero] at s_le
    linarith only [eq,pos,s_le,mul_nonneg_of_nonpos_of_nonpos bad neg]
  have half : n-l ≤ 1/2 := by nlinarith only [faithful,sq_nonneg m]
  have hs := s_le.trans (mul_le_mul_of_nonneg_left half (sub_nonneg.mpr orient.le))
  exact ⟨wp,neg,by linarith only [hs,cp,tr,wt]⟩

namespace Data
variable {f g r A : ℕ} {q α : Fin 4 → ℝ} (h : Data f g r A q α)
include h

theorem alternatives : ∃ s : ℕ,
    gap f g A = -(coeff α 2) * coeff q 2 + 2*s ∧
    ((0 < coeff α 2 ∧ coeff q 2 ≤ 0 ∧ 4*s+coeff α 2 < A) ∨
      (coeff α 2 < 0 ∧ gap f g A < cutoff g * (-coeff α 2))) := by
  obtain ⟨i,one⟩ := h.n1
  obtain ⟨s,two⟩ := h.n2
  have val : gap f g A = -(coeff α 2) * coeff q 2 + 2*s := by
    rw [h.identity]
    simp only [coeff,Fin.sum_univ_four]
    linear_combination 2*two
  refine ⟨s,val,cyclic_cases (a := α 1 - α 0) (b := α 2 - α 0) (c := α 3 - α 0)
    (l := q 1 - q 0) (m := q 2 - q 0) (n := q 3 - q 0)
    (sub_lt_sub_right h.orient _) (sub_pos.mpr (h.strict (by decide)))
    (sub_pos.mpr (h.strict (by decide))) ?_ (sub_nonneg.mpr (h.least_q _))
    (sub_nonneg.mpr (h.least_q _)) (Nat.cast_nonneg s) ?_ ?_ ?_ ?_ ?_ val h.gap_pos ?_ ?_⟩
  · exact fun eq => h.distinct.ne (by decide : (2 : Fin 4) ≠ 3) (sub_left_inj.mp eq)
  · linarith only [one,Nat.cast_nonneg (α := ℝ) i]
  · linear_combination two
  · simp only [coeff,Fin.sum_univ_four]
    ring
  · simp only [coeff,Fin.sum_univ_four]
    ring
  · rw [← h.trace,Fin.sum_univ_four]
    linarith only [h.minimum]
  · simpa using h.faithful
  · simpa using (le_abs_self _).trans h.adjacent

end Data
end CatLib.RankFive.CyclicQuartic
