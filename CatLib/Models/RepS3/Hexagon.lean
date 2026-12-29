/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:45:56 +08:00
-/
module

public import CatLib.Models.RepS3.Symbols

/-! # The three braidings for the untwisted associator -/

@[expose] public section
namespace CatLib.RepS3.Symbols
open FSymbol Term

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def base (a b c d x y : Fin 3) : Term := ⟨(numerator a b c d x y).n,0⟩

private theorem eval_base (z : ℂ) (a b c d x y : Fin 3) :
    eval z (base a b c d x y) = eval 1 (numerator a b c d x y) := by
  simp [base, eval]

private theorem hexagonInt : ∀ a b c d x t,
    Check (mul ⟨2,0⟩ (((crossing a b x).mul (base b a c d x t)).mul (crossing a c t)))
      (fun y => ((base a b c d x y).mul (crossing a y d)).mul (base b c a d y t)) := by
  decide +kernel

theorem hexagon {z : ℂ} (hz : z ^ 3 = 1) : HexagonForward (symbol 1) (exchange z) := by
  intro a b c d x t
  have h := (hexagonInt a b c d x t).eval_eq z
  have two : eval z ⟨2,0⟩ = 2 := by norm_num [eval]
  simp only [eval_mul hz, two, eval_base, Fin.sum_univ_three] at h
  simp only [symbol, exchange, Fin.sum_univ_three]
  linear_combination -h / 4

theorem supported_exchange (z : ℂ) (a b c : Fin 3) (h : ¬N a b c) :
    exchange z a b c = 0 := by
  simp [exchange,crossing,h,eval]

theorem inverse_exchange {z : ℂ} (hz : z ^ 3 = 1) :
    IsInverseBraiding N (exchange z) (exchange (z ^ 2)) := by
  have h : ∀ a b c, N a b c →
      ((crossing a b c).mul (crossing b a c).bar) = ⟨1,0⟩ := by decide
  have bar (a : Term) : eval z a.bar = eval (z ^ 2) a := by
    obtain ⟨n,p⟩ := a
    fin_cases p
    · simp [Term.bar, eval]
    · change (n : ℂ) * z ^ 2 = n * (z ^ 2) ^ 1
      simp
    · change (n : ℂ) * z ^ 1 = n * (z ^ 2) ^ 2
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hz, one_mul]
  intro a b c
  split
  · rename_i p
    rw [exchange, exchange, ← bar, ← eval_mul hz, h a b c p]
    simp [eval]
  · rename_i p
    rw [supported_exchange z a b c p, zero_mul]

theorem square {z : ℂ} (hz : z ^ 3 = 1) : (z ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]

end CatLib.RepS3.Symbols
