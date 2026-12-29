/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:28:35 +08:00
-/
module

public import CatLib.Models.RepD14.Obstruction
import Mathlib.Tactic.LinearCombination

/-! # Crossing scalars for the dihedral category of order fourteen

One doublet generates all three by successive squaring. Its self-crossing
on the next doublet determines all exchanges. The reverse hexagon fixes
the mixed terms that would otherwise depend on a second ordering.
-/

@[expose] public section
namespace CatLib.RepD14.Symbols
open FSymbol
set_option maxHeartbeats 2400000

def exchange (x : ℂ) : Cross := fun a b c =>
  if N a b c then
    if a = 0 ∨ b = 0 then 1
    else if a = 1 ∨ b = 1 then if a = 2 ∨ b = 2 then -1 else 1
    else if a = b then
      if a = 2 then if c = 0 then x ^ 6 else if c = 1 then -x ^ 6 else x
      else if a = 3 then if c = 0 then x ^ 3 else if c = 1 then -x ^ 3 else x ^ 4
      else if c = 0 then x ^ 5 else if c = 1 then -x ^ 5 else x ^ 2
    else if a = 4 ∨ b = 4 then
      if a = 2 ∨ b = 2 then if c = 3 then x ^ 4 else x ^ 3
      else if c = 2 then x else x ^ 6
    else if c = 2 then x ^ 5 else x ^ 2
  else 0

variable {R S : Cross}

private theorem value (a b c d x y) : symbol 1 a b c d x y =
    ((numerator a b c d x y).n : ℂ) / 2 := by simp [symbol]

private theorem pos (a b c d x y) (e : (numerator a b c d x y).n = 2) :
    symbol 1 a b c d x y = 1 := by norm_num [value,e]

private theorem neg (a b c d x y) (e : (numerator a b c d x y).n = -2) :
    symbol 1 a b c d x y = -1 := by norm_num [value,e]

private theorem zero (a b c d x y) (e : (numerator a b c d x y).n = 0) :
    symbol 1 a b c d x y = 0 := by norm_num [value,e]

private theorem first (h : HexagonForward (symbol 1) R) :
    R 2 3 4 = R 2 2 3 ^ 2 ∧ R 2 4 4 = R 2 2 3 ^ 3 := by
  have a := h 2 2 2 4 3 3
  have b := h 2 2 3 4 3 4
  simp (disch := decide +kernel) only [Fin.sum_univ_five, zero, pos, zero_mul,
    mul_zero, zero_add, add_zero, one_mul, mul_one] at a b
  exact ⟨a.trans (pow_two _).symm,by rw [b,a]; ring⟩

private theorem reverse (h : HexagonForward (symbol 1) S) (i : IsInverseBraiding N R S) :
    R 3 2 4 = R 2 2 3 ^ 2 ∧ R 4 2 4 = R 2 2 3 ^ 3 := by
  have w : R 2 2 3 * S 2 2 3 = 1 := (i 2 2 3).trans (ite_eq_left (by decide))
  have e (y : Label) (n : ℕ) (hn : N y 2 4) (f : S 2 y 4 = S 2 2 3 ^ n) :
      R y 2 4 = R 2 2 3 ^ n := by
    have j : R y 2 4 * S 2 y 4 = 1 := (i y 2 4).trans (ite_eq_left hn)
    apply mul_right_cancel₀ (show S 2 y 4 ≠ 0 from right_ne_zero_of_mul (j.trans_ne one_ne_zero))
    rw [j,f,← mul_pow,w,one_pow]
  exact ⟨e 3 2 (by decide) (first h).1,e 4 3 (by decide) (first h).2⟩

theorem form (h : HexagonForward (symbol 1) R) (k : HexagonForward (symbol 1) S)
    (i : IsInverseBraiding N R S) (support : ∀ a b c, ¬ N a b c → R a b c = 0)
    (l : ∀ a, R 0 a a = 1) (r : ∀ a, R a 0 a = 1) :
    R 2 2 3 ^ 7 = 1 ∧ R = exchange (R 2 2 3) := by
  have nz (a b c) (e : N a b c) : R a b c ≠ 0 := left_ne_zero_of_mul
    (show R a b c * S b a c ≠ 0 by rw [i,ite_eq_left e]; exact one_ne_zero)
  let x := R 2 2 3
  obtain ⟨r234,r244⟩ := first h
  obtain ⟨r324,r424⟩ := reverse k i
  have h243 := h 2 2 4 3 3 4
  have h232 := h 2 2 4 2 3 3
  have hpow := h 2 3 4 3 2 4
  have h133 := h 1 2 3 2 2 3
  have h144 := h 1 3 3 4 3 3
  have h220 := h 2 2 3 0 3 2
  have h313 := h 3 1 2 2 3 2
  have h414 := h 4 1 2 3 4 3
  have h110 := h 1 3 3 0 3 3
  have h122 := h 1 2 4 4 2 4
  have h212 := h 2 1 2 3 2 3
  have h221 := h 2 1 2 1 2 0
  have h334 := h 3 2 2 4 4 4
  have h343 := h 3 2 3 3 4 4
  have h342 := h 3 2 4 2 4 3
  have h322 := h 3 3 4 2 4 2
  have h330 := h 3 2 2 0 2 2
  have h331 := h 3 2 2 1 2 2
  have h433 := h 4 2 2 3 4 4
  have h442 := h 4 2 3 2 4 3
  have h432 := h 4 3 4 2 3 2
  have h423 := h 4 2 3 3 4 2
  have h440 := h 4 2 3 0 3 2
  have h441 := h 4 2 3 1 3 2
  simp (disch := decide +kernel) only [Fin.sum_univ_five, zero, pos, neg, zero_mul,
    mul_zero, zero_add, add_zero, one_mul, mul_one] at h243 h232 hpow h133 h144 h220 h313 h414 h110 h122 h212 h221
  simp (disch := decide +kernel) only [Fin.sum_univ_five, zero, pos, neg, zero_mul,
    mul_zero, zero_add, add_zero, one_mul, mul_one] at h334 h343 h342 h322 h330 h331 h433 h442 h432 h423 h440 h441
  have r243 : R 2 4 3 = x ^ 4 := by
    rw [r244] at h243
    unfold x at *
    linear_combination h243
  have r232 : R 2 3 2 = x ^ 5 := by
    rw [r243] at h232
    unfold x at *
    linear_combination h232
  have seventh : x ^ 7 = 1 := by
    rw [r232,r244] at hpow
    apply mul_right_cancel₀ (nz 2 2 3 (by decide))
    unfold x at *
    linear_combination -hpow
  have r133 : R 1 3 3 = 1 := by
    apply mul_right_cancel₀ (nz 1 2 2 (by decide))
    linear_combination h133
  have r144 : R 1 4 4 = 1 := by
    rw [r133] at h144
    linear_combination h144
  have r220 : R 2 2 0 = x ^ 6 := by
    rw [r232] at h220
    unfold x at *
    linear_combination h220
  have r313 : R 3 1 3 = 1 := by
    apply mul_right_cancel₀ (nz 3 2 2 (by decide))
    linear_combination h313
  have r414 : R 4 1 4 = 1 := by
    apply mul_right_cancel₀ (nz 4 2 3 (by decide))
    linear_combination h414
  have r110 : R 1 1 0 = 1 := by
    rw [r133] at h110
    linear_combination -h110
  have r122 : R 1 2 2 = -1 := by
    apply mul_right_cancel₀ (nz 1 4 4 (by decide))
    linear_combination h122
  have r212 : R 2 1 2 = -1 := by
    apply mul_right_cancel₀ (nz 2 2 3 (by decide))
    linear_combination h212
  have r221 : R 2 2 1 = -x ^ 6 := by
    rw [r212,r220] at h221
    linear_combination h221
  have r334 : R 3 3 4 = x ^ 4 := by
    rw [r324] at h334
    unfold x at *
    linear_combination h334
  have r343 : R 3 4 3 = x ^ 6 := by
    rw [r324,r334] at h343
    unfold x at *
    linear_combination h343
  have r342 : R 3 4 2 = x := by
    rw [r324,r343] at h342
    unfold x at *
    linear_combination h342 + x ^ 1 * seventh
  have r322 : R 3 2 2 = x ^ 5 := by
    rw [r334,r342] at h322
    linear_combination h322
  have r330 : R 3 3 0 = x ^ 3 := by
    rw [r322] at h330
    linear_combination h330 + x ^ 3 * seventh
  have r331 : R 3 3 1 = -x ^ 3 := by
    rw [r322] at h331
    linear_combination h331 - x ^ 3 * seventh
  have r433 : R 4 3 3 = x ^ 6 := by
    rw [r424] at h433
    unfold x at *
    linear_combination h433
  have r442 : R 4 4 2 = x ^ 2 := by
    rw [r424,r433] at h442
    unfold x at *
    linear_combination h442 + x ^ 2 * seventh
  have r432 : R 4 3 2 = x := by
    rw [r433,r442] at h432
    linear_combination h432 + x ^ 1 * seventh
  have r423 : R 4 2 3 = x ^ 4 := by
    rw [r424,r432] at h423
    unfold x at *
    linear_combination h423
  have r440 : R 4 4 0 = x ^ 5 := by
    rw [r423,r432] at h440
    linear_combination h440
  have r441 : R 4 4 1 = -x ^ 5 := by
    rw [r423,r432] at h441
    linear_combination h441
  refine ⟨seventh,?_⟩
  funext a b c
  by_cases h : N a b c
  · change R a b c = exchange x a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact (absurd h (by decide)) | exact l _ | exact r _ | rfl |
        exact r110 | exact r122 | exact r133 | exact r144 | exact r212 | exact r220 |
        exact r221 | exact r232 | exact r234 | exact r243 | exact r244 | exact r313 |
        exact r322 | exact r324 | exact r330 | exact r331 | exact r334 | exact r342 |
        exact r343 | exact r414 | exact r423 | exact r424 | exact r432 | exact r433 |
        exact r440 | exact r441 | exact r442
  · rw [support _ _ _ h, exchange, ite_eq_right h]

end CatLib.RepD14.Symbols
