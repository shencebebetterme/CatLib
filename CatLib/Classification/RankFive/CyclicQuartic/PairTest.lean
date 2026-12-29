/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:27:31 +08:00
-/
module

public import CatLib.Classification.RankFive.CyclicQuartic.Candidates
public import CatLib.Classification.RankFive.CyclicQuartic.Signs

/-!
# Passing the cyclic Fourier bounds to integers

The translated test uses `z = L - 2s`, which is nonnegative, and
`4s + |w| < A`. Both inequalities can be squared with no rounding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.CyclicQuartic
open QuarticTrace
set_option maxHeartbeats 620000

variable {f g r A u L s : ℕ} {v w : ℝ} {q α : Fin 4 → ℝ}

theorem cap_cast (g : ℕ) : (cap g : ℝ) = 1000 * cutoff g := by
  by_cases p : g = 4 <;> norm_num [cutoff,cap,p]

theorem cutoff_bounds (g : ℕ) : 1/2 < cutoff g ∧ cutoff g ≤ 708/1000 := by
  unfold cutoff
  split <;> norm_num

private theorem direct (sq : w^2 = u) (lt : (L : ℝ) < cutoff g * (-w)) :
    pairTest g A L u = true := by
  rw [pairTest,Bool.or_eq_true]
  refine .inl (decide_eq_true ?_)
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  have le : 1000*(L : ℝ) < cap g * (-w) := by
    rw [cap_cast,mul_assoc]
    linarith
  have h := pow_lt_pow_left₀ le (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow,neg_sq,sq] at h
  norm_num at h
  exact h

private theorem shifted (sq : w^2 = u) (bound : |v| ≤ cutoff g)
    (special : v^2 ≤ 1/3 ∨ IsSquare (2*u))
    (eq : (L : ℝ) = -w*v + 2*s) (pos : 0 < w) (neg : v ≤ 0) (lt : 4*s+w < A) :
    pairTest g A L u = true := by
  have le : 2*s ≤ L := by
    exact_mod_cast (show 2*(s : ℝ) ≤ L by
      linarith only [eq,mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr pos.le) neg])
  have sa : 4*s < A := by exact_mod_cast (show 4*(s : ℝ) < A by linarith)
  have lower : u < (A-4*s)^2 := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [Nat.cast_pow,Nat.cast_sub sa.le,← sq]
    push_cast
    nlinarith
  let z := L-2*s
  have val : (z : ℝ) = -w*v := by
    rw [show z = L-2*s from rfl,Nat.cast_sub le]
    push_cast
    linarith
  have square : (z : ℝ)^2 = u*v^2 := by rw [val,mul_pow,neg_sq,sq]
  have b : 1000000*z^2 ≤ cap g ^ 2 * u := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    rw [square,cap_cast]
    have vb := pow_le_pow_left₀ (abs_nonneg v) bound 2
    rw [sq_abs] at vb
    linear_combination 1000000*(u : ℝ)*vb
  rw [pairTest,Bool.or_eq_true]
  refine .inr (List.any_eq_true.mpr
    ⟨s,List.mem_range.mpr (by omega),decide_eq_true ⟨sa,lower,b,?_⟩⟩)
  rcases special with p | ⟨k,hk⟩
  · left
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    rw [square]
    linear_combination 3*(u : ℝ)*p
  · right
    rw [hk,Nat.sqrt_eq,Nat.pow_two]

namespace Data
variable (h : Data f g r A q α)
include h

theorem test (val : gap f g A = (L : ℝ)) :
    ∃ u : ℕ, (coeff α 2)^2 = u ∧ u < A^2 ∧ ¬ IsSquare u ∧ u + 16*r^2 ≡ A^2 [MOD 4*g] ∧
      1000*L < cap g * A ∧ pairTest g A L u = true := by
  obtain ⟨s,eq,alt⟩ := h.alternatives
  rw [val] at eq alt
  have nz : coeff α 2 ≠ 0 := alt.elim (fun t => t.1.ne') (fun t => t.1.ne)
  obtain ⟨u,sq,ns,cong,special⟩ := h.square nz
  have lo : 0 < α 2 := h.minimum.trans (h.strict (by decide))
  have bot : -coeff α 2 < A := by
    rw [coeff,h.trace]
    linarith [h.minimum]
  have top : coeff α 2 < A := by
    rw [coeff,← h.trace,Fin.sum_univ_four]
    linarith only [h.minimum,h.least 1,h.least 3]
  have small : u < A^2 := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [← sq,Nat.cast_pow]
    nlinarith only [mul_pos (sub_pos.mpr top) (sub_pos.mpr bot)]
  have b := (cutoff_bounds g).1
  have bp : 0 < cutoff g := by linarith
  have weak : (L : ℝ) < cutoff g * A := by
    rcases alt with ⟨pos,_,lt⟩ | ⟨_,lt⟩
    · have v : -(coeff q 2) ≤ cutoff g := (neg_le_abs _).trans h.bound
      nlinarith only [eq,mul_le_mul_of_nonneg_right v pos.le,
        mul_lt_mul_of_pos_left lt bp,mul_le_mul_of_nonneg_right b.le (Nat.cast_nonneg (α := ℝ) s)]
    exact lt.trans (mul_lt_mul_of_pos_left bot bp)
  refine ⟨u,sq,small,ns,cong,?_,?_⟩
  · apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    rw [cap_cast,mul_assoc]
    linarith
  rcases alt with ⟨pos,neg,lt⟩ | ⟨_,lt⟩
  · exact shifted sq h.bound special eq pos neg lt
  exact direct sq lt

end Data
end CatLib.RankFive.CyclicQuartic
