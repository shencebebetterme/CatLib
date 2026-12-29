/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:21:57 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Input
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Fourier and congruence identities in quartic descent

In both groups the total gap is determined by the trace. Resolving it
on the three pair partitions gives the biquadratic Fourier formula and,
after combining the two adjacent partitions, its cyclic counterpart.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.QuarticTrace

/-- Sum of the three nonidentity translate multiplicities. -/
def gap (f g A : ℕ) : ℝ :=
  (1 - 1/(g : ℝ))*A - 4*(1 - 1/(f : ℝ))

namespace TraceData
variable {f g r A : ℕ} {q α : Fin 4 → ℝ} (h : TraceData f g r A q α)

include h

theorem gap_pos : 0 < gap f g A := by
  have fg : (f : ℝ) ≤ g := by
    exact_mod_cast (show f ≤ g by rw [h.prod]; exact Nat.le_mul_of_pos_right f h.pos)
  have fp : (1 : ℝ) < f := by exact_mod_cast (show 1 < f by have := h.low; omega)
  have gt : (4 : ℝ) < A := by exact_mod_cast h.large
  have pos : 0 < (1 - 1/(f : ℝ)) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < f),one_mul]
    exact fp
  have d := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < f) fg
  unfold gap
  nlinarith only [mul_pos pos (sub_pos.mpr gt),
    mul_nonneg (sub_nonneg.mpr d) (Nat.cast_nonneg (α := ℝ) A)]

theorem identity :
    gap f g A = (-coeff q 1) * coeff α 1 - (-coeff q 2) * (-coeff α 2) +
      coeff q 3 * (-coeff α 3) := by
  rw [gap,← h.mass,← h.pair,← h.trace]
  simp only [coeff,Fin.sum_univ_four]
  ring

theorem strict {i : Fin 4} (ne : i ≠ 0) : α 0 < α i :=
  (h.least i).lt_of_ne (h.distinct.ne (Ne.symm ne))

theorem g_low : 4 ≤ g := h.low.trans <| by
  rw [h.prod]
  exact Nat.le_mul_of_pos_right f h.pos

theorem mass_gap : (g : ℝ) * gap f g A = (g-1 : ℝ)*A - 4*(g-r : ℝ) := by
  have fp : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by have := h.low; omega)
  have gp : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by have := h.g_low; omega)
  have eg : (g : ℝ) / f = r := by rw [h.prod,Nat.cast_mul]; field_simp
  unfold gap
  rw [← eg]
  field_simp

/-- The two integer coordinates of the trace and its gap. -/
theorem trace_index : ∃ k : ℕ, A = 4*r+g*k ∧ gap f g A = ((4*(r-1)+(g-1)*k : ℕ) : ℝ) := by
  have le : 4*r ≤ A := by
    by_contra! lt
    have d := (Nat.modEq_iff_dvd' lt.le).mp h.cong
    have p := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) d
    have b : 4*r ≤ g := by rw [h.prod]; exact Nat.mul_le_mul_right r h.low
    have := h.large
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp h.cong.symm
  have tr : A = 4*r+g*k := by omega
  refine ⟨k,tr,?_⟩
  have gp : 4 ≤ g := h.g_low
  apply mul_left_cancel₀ (show (g : ℝ) ≠ 0 by exact_mod_cast (show g ≠ 0 by omega))
  rw [h.mass_gap,tr]
  push_cast [Nat.cast_sub (show 1 ≤ g by omega),Nat.cast_sub h.pos]
  ring

end TraceData
end CatLib.RankFive.QuarticTrace
