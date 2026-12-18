/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:31:57 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Product

/-! # Signs of the odd orthogonal sine products -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType RootPairing QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Sine factors after the Galois substitution of exponent 9 + 8n. -/
def changed (n m : ℕ) : ℝ := (-1)^m * Real.sin (Real.pi * (9*m) / (8*n))

theorem strip {n m k : ℕ} (lo : k*(8*n) < 9*m) (hi : 9*m < (k+1)*(8*n)) :
    0 < (-1:ℝ)^(k+m) * changed n m := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have a : (k:ℝ)*(8*n) < 9*m := by exact_mod_cast lo
  have b : 9*(m:ℝ) < (k+1:ℝ)*(8*n) := by exact_mod_cast hi
  have h : 0 < Real.sin (Real.pi * (9*m) / (8*n) - k * Real.pi) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [sub_pos,lt_div_iff₀ (by positivity)]
      convert mul_lt_mul_of_pos_left a Real.pi_pos using 1
      ring
    · rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
      convert mul_lt_mul_of_pos_left b Real.pi_pos using 1
      ring
  rw [Real.sin_sub_nat_mul_pi] at h
  rw [changed,pow_add,mul_assoc,← mul_assoc ((-1:ℝ)^m),
    ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  exact h

theorem pair_pos {n m l k : ℕ} (same : l = m + 2)
    (ord : m ≤ l) (a : k*(8*n) < 9*m) (b : 9*l < (k+1)*(8*n)) :
    0 < changed n m * changed n l := by
  have e : (-1:ℝ)^m = (-1:ℝ)^l := by
    rw [same,pow_add];norm_num
  have h := mul_pos (strip a (lt_of_le_of_lt (Nat.mul_le_mul_left _ ord) b))
    (strip (lt_of_lt_of_le a (Nat.mul_le_mul_left _ ord)) b)
  rwa [mul_mul_mul_comm,show (-1:ℝ)^(k+m) = (-1:ℝ)^(k+l) by rw [pow_add,pow_add,e],← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul] at h

theorem paired_product (f : ℕ → ℝ) (s : ℕ)
    (h : ∀ i < s, 0 < f (2*i) * f (2*i+1)) : 0 < ∏ i ∈ Finset.range (2*s), f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,Finset.prod_range_succ,Finset.prod_range_succ,mul_assoc]
    exact mul_pos (ih (fun i hi => h i (by omega))) (h s (by omega))

theorem long_pos {n t : ℕ} (eq : n = 18*t+5) (i : Fin n) :
    0 < ∏ j ∈ Finset.range (2*(n-1-i.val)), changed n (2*(j+1)) := by
  refine paired_product (fun j => changed n (2*(j+1))) _ ?_
  intro j hj
  have e : ∃ k : ℕ, k*(8*n) < 9*(2*(2*j+1)) ∧ 9*(2*(2*j+1+1)) < (k+1)*(8*n) := by
    by_cases h₁ : j < 4*t+1
    · exact ⟨0,by omega⟩
    by_cases h₂ : j < 8*t+2
    · exact ⟨1,by omega⟩
    by_cases h₃ : j < 12*t+3
    · exact ⟨2,by omega⟩
    by_cases h₄ : j < 16*t+4
    · exact ⟨3,by omega⟩
    exact ⟨4,by omega⟩
  obtain ⟨k,a,b⟩ := e
  exact pair_pos (by omega) (by omega) a b

theorem short_neg {n t : ℕ} (eq : n = 18*t+5) :
    (∏ i ∈ Finset.range n, changed n (2*i+1)) < 0 := by
  have h : n = 2*(9*t+2)+1 := by omega
  rw [show Finset.range n = Finset.range (2*(9*t+2)+1) from congrArg Finset.range h,
    Finset.prod_range_succ]
  apply mul_neg_of_pos_of_neg
  · refine paired_product (fun i => changed n (2*i+1)) _ ?_
    intro i hi
    have e : ∃ k : ℕ, k*(8*n) < 9*(2*(2*i)+1) ∧ 9*(2*(2*i+1)+1) < (k+1)*(8*n) := by
      by_cases h₁ : i < 4*t+1
      · exact ⟨0,by omega⟩
      by_cases h₂ : i < 8*t+2
      · exact ⟨1,by omega⟩
      exact ⟨2,by omega⟩
    obtain ⟨k,a,b⟩ := e
    exact pair_pos (by omega) (by omega) a b
  · have a := strip (k := 2) (n := n) (m := 2*(2*(9*t+2))+1) (by omega) (by omega)
    rw [show 2 + (2*(2*(9*t+2))+1) = 2*(2*(9*t+2)+1)+1 by omega,
      pow_succ,pow_mul] at a
    simpa using a

end CatLib.WZW.TypeB
