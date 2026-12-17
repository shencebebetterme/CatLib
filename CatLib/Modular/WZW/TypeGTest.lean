/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:05:49 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGLetterBounds
public import CatLib.Modular.WZW.TypeGVector

/-! # Separating the highest short-root step in G₂

The three positive short roots have letters yz, y and z. Subtracting
a linear combination of the twist ratio and its inverse from the
change in the vector character kills the two smaller steps. At the
largest step, the remaining factors are nonzero throughout the alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def traceLetters (y z : ℂ) := 1 + (y*z + (y*z)⁻¹ + (y+y⁻¹) + (z+z⁻¹))

def correction (q p r : ℂ) :=
  (q-1) * ((q+1)/q * ((r-1)+(1-r⁻¹)) + (r-1)/(q*p) + p*(1-r⁻¹))

theorem correction_one (q p : ℂ) : correction q p 1 = 0 := by simp [correction]

private theorem top_shift {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    traceLetters (q*y) (q*z) - traceLetters y z - correction q (y*z) (q*(y*z)) =
      -(q-1)*(1-(q*(y*z))⁻¹)*(y-1)*(z-1) := by
  unfold traceLetters correction
  field_simp
  ring

private theorem left_shift {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    traceLetters (q^2*y) (z/q) - traceLetters y z - correction q (y*z) (q*y) = 0 := by
  unfold traceLetters correction
  field_simp
  ring

private theorem right_shift {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    traceLetters (y/q) (q^2*z) - traceLetters y z - correction q (y*z) (q*z) = 0 := by
  unfold traceLetters correction
  field_simp
  ring

variable {k : ℕ} (hk : 1 ≤ k)
local notation "L" => Weight G₂ k
local notation "V" => vector hk
local notation "P" => G₂.probeValue k (Weight.integrableModule (V))

theorem letter_mul (a : Fin 2 → ℕ) : letter k a 0 = letter k a 1 * letter k a 2 := by
  rw [letter_zero,letter_one,letter_two,← pow_add]
  congr 1
  omega

theorem vector_trace (a : Fin 2 → ℕ) : (P) a = traceLetters (letter k a 1) (letter k a 2) := by
  rw [vector_probe, Fin.sum_univ_three]
  simp only [y, letter_mul,traceLetters]

private theorem left_letters (a b : Fin 2 → ℕ) (i : Fin 3)
    (he : (fun j => (b j : ℤ)) = (fun j => (a j : ℤ)) + eps i) :
    letter k b 1 = ![v k * letter k a 1, v k ^ 2 * letter k a 1, letter k a 1 / v k] i := by
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  fin_cases i <;> simp [eps,letter_one] at h₀ h₁ ⊢
  · rw [← pow_succ']; congr 1; omega
  · rw [← pow_add]; congr 1; omega
  · rw [eq_div_iff (v_ne_zero k), ← pow_succ]; congr 1; omega

private theorem right_letters (a b : Fin 2 → ℕ) (i : Fin 3)
    (he : (fun j => (b j : ℤ)) = (fun j => (a j : ℤ)) + eps i) :
    letter k b 2 = ![v k * letter k a 2, letter k a 2 / v k, v k ^ 2 * letter k a 2] i := by
  have h₁ := congrFun he 1
  fin_cases i <;> simp [eps,letter_two] at h₁ ⊢
  · rw [← pow_succ']; congr 1; omega
  · rw [eq_div_iff (v_ne_zero k), ← pow_succ]; congr 1; omega
  · rw [← pow_add]; congr 1; omega

theorem shift_test (a : L) (b : Fin 2 → ℕ) (i : Fin 3)
    (he : (fun j => (b j : ℤ)) = a.degree + eps i) :
    (P) b - (P) a.val - correction (v k) (letter k a.val 0) (v k * letter k a.val i) ≠ 0 ↔
      i = 0 := by
  rw [vector_trace, vector_trace, left_letters a.val b i he, right_letters a.val b i he,
    letter_mul]
  have hy := letter_ne_zero k a.val 1
  have hz := letter_ne_zero k a.val 2
  have hq := v_ne_zero k
  fin_cases i
  · simp only [Fin.zero_eta,Fin.isValue,Matrix.cons_val_zero,letter_mul,top_shift hq hy hz,
      iff_true]
    obtain ⟨hy',hz',_,hb⟩ := letter_bounds k a
    have hq' : v k ≠ 1 := by
      simpa using (v_primitive k).pow_ne_one_of_pos_of_lt
        (by decide : (1 : ℕ) ≠ 0) (by have := G₂.shiftedLevel_pos k; omega)
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hq')) ?_)
      (sub_ne_zero.mpr hy')) (sub_ne_zero.mpr hz')
    apply sub_ne_zero.mpr
    rw [← letter_mul]
    exact fun e => hb 0 (inv_eq_one.mp e.symm)
  · simp [left_shift hq hy hz]
  · simp [right_shift hq hy hz]

end CatLib.WZW.TypeG
