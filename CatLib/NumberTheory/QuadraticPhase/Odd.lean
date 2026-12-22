/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:43:11 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticPhase.FourierTrace
import Mathlib.Tactic.Linarith

/-! # Phase of a primitive quadratic sum for any odd modulus -/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticPhase
open AddChar Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem phase {z : ℂ} (h : Odd n) (nz : z * conj z = 1)
    (rank : ∃ m : ℕ, (4:ℂ)*m = n + z + 1 + conj z) :
    z = (-1:ℂ)^(n/2) * conj z := by
  obtain ⟨m,e⟩ := rank
  have eq := congrArg Complex.re e
  norm_num [mul_re] at eq
  have r := congrArg Complex.re nz
  simp only [mul_re,conj_re,conj_im,mul_neg,sub_neg_eq_add,one_re] at r
  have lo : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
  have hi : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have a : n ≤ 4*m+1 := by
    exact_mod_cast (show (n:ℝ) ≤ 4*m+1 by linarith)
  have b : 4*m ≤ n+3 := by
    exact_mod_cast (show (4:ℝ)*m ≤ n+3 by linarith)
  obtain ⟨k,h⟩ := h
  rcases Nat.even_or_odd (n/2) with ev | od
  · rw [ev.neg_one_pow,one_mul]
    obtain ⟨l,e⟩ := ev
    have f : z.re = 1 ∨ z.re = -1 := by
      rcases (show 4*m = n+3 ∨ 4*m+1 = n by omega) with e|e
      · have : (4:ℝ)*m = n+3 := by exact_mod_cast e
        left; linarith
      have : (4:ℝ)*m+1 = n := by exact_mod_cast e
      right; linarith
    have g : z.im = 0 := by rcases f with f|f <;> nlinarith
    apply Complex.ext <;> simp [g]
  rw [od.neg_one_pow,neg_one_mul]
  obtain ⟨l,e⟩ := od
  have : (4:ℝ)*m = n+1 := by exact_mod_cast (show 4*m = n+1 by omega)
  have g : z.re = 0 := by linarith
  apply Complex.ext <;> simp [g]

theorem odd_phase {ψ : Char n} (h : Odd n) (p : ψ.IsPrimitive) :
    gauss ψ = (-1:ℂ)^(n/2) * conj (gauss ψ) := by
  let c : ℂ := (Real.sqrt n : ℂ)⁻¹
  have rc : conj c = c := by simp [c]
  have nr : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have sqc : c*c*n = 1 := by
    have e : (Real.sqrt n : ℂ)^2 = n := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
    rw [← sq]
    unfold c
    rw [inv_pow,e,inv_mul_cancel₀ nr]
  have nc : c ≠ 0 := fun e => zero_ne_one (α:=ℂ) (by rw [← sqc,e,mul_zero,zero_mul])
  apply mul_left_cancel₀ nc
  rw [mul_left_comm c _ (conj _),← show conj (c * gauss ψ) = c * conj (gauss ψ) by rw [map_mul,rc]]
  apply phase h _ (odd_trace h p rc sqc)
  rw [map_mul,rc,mul_mul_mul_comm,odd_norm h p,sqc]

end CatLib.QuadraticPhase
