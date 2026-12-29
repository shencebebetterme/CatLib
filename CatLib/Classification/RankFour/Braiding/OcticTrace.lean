/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:07:22 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A self-crossing trace obstruction in the quadratic field of discriminant five

With opposite fourth roots as twists, the traces on both noninvertible
channels are integer multiples of odd eighth roots of unity. The real
part of the square of their sum is an even integer. This conflicts with
the quadratic equation of the dimension in the 2D2 table.
-/

@[expose] public section
namespace CatLib.RankFour.Model.Exchange

private lemma not_even_square {d : ℝ} (lo : 4 < d) (quad : d^2 = 1 + 4*d)
    (a k : ℤ) (eq : (d+a)^2 = d^2 * (2 * (k:ℝ))) : False := by
  have irr : Irrational d := by
    have e : (d - 2)^2 = 5 := by linarith only [quad]
    have h := ((by decide : Nat.Prime 5).irrational_sqrt).natCast_add 2
    norm_num at h
    rwa [← e,Real.sqrt_sq (by linarith : 0 ≤ d-2),add_sub_cancel] at h
  let A : ℤ := 2*k - 1 - a^2
  let B : ℤ := 2*a + 4 - 8*k
  have rel : d * (B:ℝ) = A := by
    dsimp only [A,B]
    push_cast
    linear_combination eq + (2 * (k:ℝ) - 1) * quad
  have zero : B = 0 := by
    by_contra h
    exact irr.ne_rational A B ((eq_div_iff (by exact_mod_cast h)).mpr rel)
  have za : A = 0 := by
    rw [zero,Int.cast_zero,mul_zero] at rel
    exact_mod_cast rel.symm
  dsimp only [A,B] at za zero
  have prod : a * (2*a - 1) = 0 := by nlinarith only [za,zero]
  rcases mul_eq_zero.mp prod with q | q
  · rw [q] at za
    norm_num at za
    omega
  · omega

/-- No trace with these four channel twists and this ordinary dimension
can satisfy the ribbon self-crossing formula. -/
theorem octic_trace_obstruction {d : ℝ} (lo : 4 < d) (quad : d^2 = 1 + 4*d)
    {t u v : ℂ} (sq : t^2 = -1) (hu : u^2 = t) (hv : v^2 = -t)
    (a b c : ℤ)
    (trace : -(d:ℂ) = a + (d:ℂ) * (b * u) + (d:ℂ) * (c * v)) : False := by
  have pair : (u*v)^2 = 1 := by rw [mul_pow,hu,hv,mul_neg,← pow_two,sq,neg_neg]
  obtain ⟨k,hk⟩ : ∃ k : ℤ, (b:ℂ) * c * (u*v) = k := by
    rcases sq_eq_one_iff.mp pair with h|h
    · exact ⟨b*c,by rw [h,mul_one,Int.cast_mul]⟩
    · exact ⟨-(b*c),by rw [h,mul_neg_one,Int.cast_neg,Int.cast_mul]⟩
  have sum : (d:ℂ) + a = -((d:ℂ) * ((b:ℂ) * u + c * v)) := by
    linear_combination -trace
  have cross : ((b:ℂ) * u + c * v)^2 = ((b:ℂ)^2 - (c:ℂ)^2) * t + 2*k := by
    linear_combination (b:ℂ)^2 * hu + (c:ℂ)^2 * hv + 2*hk
  have e : (((d+a)^2 : ℝ) : ℂ) =
      ((d^2:ℝ) : ℂ) * ((((b:ℝ)^2 - (c:ℝ)^2 : ℝ) : ℂ) * t + ((2*(k:ℝ):ℝ):ℂ)) := by
    push_cast
    rw [sum,neg_sq,mul_pow,cross]
  have re : t.re = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq.trans Complex.I_sq.symm) with h|h <;> simp [h]
  apply not_even_square lo quad a k
  simpa only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,re,
    zero_mul,mul_zero,sub_zero,zero_add] using congrArg Complex.re e

end CatLib.RankFour.Model.Exchange
