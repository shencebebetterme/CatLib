/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:29:44 +08:00
-/
module

public import CatLib.Models.RepD10.Obstruction
import Mathlib.Tactic.LinearCombination

/-! # Crossing scalars on the untwisted dihedral tensor category

The eigenvalue on the summand of label three in the square of label
two determines the exchange on all pairs. The reverse hexagon recovers
the eigenvalue in the opposite ordering of a mixed product.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD10.Symbols
open FSymbol
set_option maxHeartbeats 2000000

abbrev Cross := Fin 4 → Fin 4 → Fin 4 → ℂ

def exchange (x : ℂ) : Cross := fun a b c =>
  if N a b c then
    if a = 0 ∨ b = 0 then 1
    else if a = 1 ∨ b = 1 then if a = b then 1 else -1
    else if a = b then
      if a = 2 then if c = 0 then x ^ 4 else if c = 1 then -x ^ 4 else x
      else if c = 0 then x else if c = 1 then -x else x ^ 4
    else if c = 2 then -x ^ 3 else x ^ 2
  else 0

variable {R S : Cross}

theorem form (h : HexagonForward (symbol 1) R) (k : HexagonForward (symbol 1) S)
    (i : IsInverseBraiding N R S) (support : ∀ a b c, ¬ N a b c → R a b c = 0)
    (l : ∀ a, R 0 a a = 1) (r : ∀ a, R a 0 a = 1) :
    R 2 2 3 ^ 5 = 1 ∧ R = exchange (R 2 2 3) := by
  have val (a b c d x y) : symbol 1 a b c d x y =
      ((numerator a b c d x y).n : ℂ) / 2 := by simp [symbol]
  have zero (a b c d x y) (e : (numerator a b c d x y).n = 0) :
      symbol 1 a b c d x y = 0 := by norm_num [val,e]
  have pos (a b c d x y) (e : (numerator a b c d x y).n = 2) :
      symbol 1 a b c d x y = 1 := by norm_num [val,e]
  have neg (a b c d x y) (e : (numerator a b c d x y).n = -2) :
      symbol 1 a b c d x y = -1 := by norm_num [val,e]
  have a := h 2 2 2 3 3 3
  have a' := k 2 2 2 3 3 3
  have b := h 2 3 3 3 2 2
  have c := h 2 2 3 2 3 3
  have d := h 3 2 3 3 2 2
  have e := h 2 2 3 0 3 2
  have f := h 2 2 3 1 3 2
  have g := h 3 2 2 2 3 3
  have p := h 3 2 2 0 2 2
  have q := h 3 2 2 1 2 2
  have u := h 1 2 3 2 2 3
  have v := h 1 2 3 3 2 3
  have w := h 2 1 2 3 2 3
  have t := h 3 1 3 2 3 2
  have m := h 1 2 2 0 2 2
  simp (disch := decide +kernel) only [Fin.sum_univ_four, zero, pos, neg, zero_mul,
    mul_zero, zero_add, add_zero, one_mul, mul_one] at a a' b c d e f g p q u v w t m
  have nz (x y z) (h : N x y z) : R x y z ≠ 0 := left_ne_zero_of_mul
    (show R x y z * S y x z ≠ 0 by rw [i,ite_eq_left h]; exact one_ne_zero)
  let x := R 2 2 3
  have nx : x ≠ 0 := nz 2 2 3 (by decide)
  have r233 : R 2 3 3 = x ^ 2 := by unfold x; linear_combination a
  rw [r233] at c
  have r232 : R 2 3 2 = -x ^ 3 := by unfold x at *; linear_combination -c
  have fifth : x ^ 5 = 1 := by
    rw [r232] at b
    apply mul_right_cancel₀ nx
    unfold x at *
    linear_combination b
  have r323 : R 3 2 3 = x ^ 2 := by
    have j : R 3 2 3 * S 2 3 3 = 1 := (i 3 2 3).trans (ite_eq_left (by decide))
    have j' : x * S 2 2 3 = 1 := (i 2 2 3).trans (ite_eq_left (by decide))
    apply mul_right_cancel₀ (show S 2 3 3 ≠ 0 from right_ne_zero_of_mul (j.trans_ne one_ne_zero))
    rw [j,a',← pow_two,← mul_pow,j',one_pow]
  rw [r323] at g d
  have r332 : R 3 3 2 = x ^ 4 := by linear_combination -g
  rw [r332] at d
  have r322 : R 3 2 2 = -x ^ 3 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 nx)
    linear_combination -d + x^2 * fifth
  rw [r232] at e f
  have r220 : R 2 2 0 = x ^ 4 := by unfold x at *; linear_combination -e
  have r221 : R 2 2 1 = -x ^ 4 := by unfold x at *; linear_combination -f
  rw [r322] at p q
  have r330 : R 3 3 0 = x := by linear_combination -p + x * fifth
  have r331 : R 3 3 1 = -x := by linear_combination -q - x * fifth
  have r122 : R 1 2 2 = -1 := by
    apply mul_right_cancel₀ (nz 1 3 3 (by decide))
    linear_combination v
  have r133 : R 1 3 3 = -1 := by
    apply mul_right_cancel₀ (nz 1 2 2 (by decide))
    linear_combination -u
  have r212 : R 2 1 2 = -1 := by
    apply mul_right_cancel₀ (nz 2 2 3 (by decide))
    linear_combination -w
  have r313 : R 3 1 3 = -1 := by
    apply mul_right_cancel₀ (nz 3 3 2 (by decide))
    linear_combination t
  rw [r122] at m
  have r110 : R 1 1 0 = 1 := by linear_combination m
  refine ⟨fifth,?_⟩
  funext a b c
  by_cases h : N a b c
  · change R a b c = exchange x a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact (absurd h (by decide)) | exact l _ | exact r _ | rfl |
        exact r110 | exact r122 | exact r133 | exact r212 | exact r313 |
        exact r220 | exact r221 | exact r233 | exact r232 | exact r323 |
        exact r322 | exact r330 | exact r331 | exact r332
  · rw [support _ _ _ h, exchange, ite_eq_right h]

end CatLib.RepD10.Symbols
