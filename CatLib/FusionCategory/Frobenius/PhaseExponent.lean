/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:01:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairCongruences

/-! # Arithmetic of repeated prime powers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower

theorem scale_dvd {u : ℂ} {l : ℕ} {m : ℤ} (hl : IsIntegral ℤ (u * l))
    (h : (l : ℤ) ∣ m) : IsIntegral ℤ (u * m) := by
  obtain ⟨v,rfl⟩ := h
  rw [Int.cast_mul,Int.cast_natCast,← mul_assoc]
  exact hl.mul (isIntegral_intCast _)

/-- On the element c the phase already acts like ε. So its h-th power
acts like ε^h, without cancellation of c modulo the prime. -/
theorem scale_iterate {u t : ℂ} (ht : IsIntegral ℤ t) (c m n ε : ℤ) (h : ℕ)
    (old : IsIntegral ℤ (u * (m - t * c)))
    (sign : IsIntegral ℤ (u * ((m - ε*c : ℤ) : ℂ)))
    (step : IsIntegral ℤ (u * (n - t^h * c))) :
    IsIntegral ℤ (u * ((n - ε^h*c : ℤ) : ℂ)) := by
  have eq : IsIntegral ℤ (u * c * (t - ε)) := by
    convert sign.sub old using 1
    push_cast
    ring
  convert step.add (scaled_power ht (isIntegral_intCast _) eq h) using 1
  push_cast
  ring

/-- The exponent ratio is the geometric sum. For an odd base its
parity is the parity of the number of iterations. -/
theorem phase_exponent (N : ℕ) (pos : 0 < N) (j : ℕ) (ε : ℤ)
    (sign : ε = 1 ∨ ε = -1) (odd : ε = -1 → Odd N) :
    ∃ e : ℕ, N^j - 1 = (N-1)*e ∧ ε^(e*e) = ε^j := by
  have ex : ∃ e : ℕ, N^j - 1 = (N-1)*e ∧ ε^e = ε^j := by
    induction j with
    | zero => exact ⟨0,by simp,by simp⟩
    | succ j ih =>
      obtain ⟨e,h,he⟩ := ih
      refine ⟨N^j+e,?_,?_⟩
      · rw [mul_add,← h,pow_succ,mul_comm _ N,Nat.sub_mul,one_mul]
        have h1 := pow_pos pos j
        have h2 := Nat.le_mul_of_pos_left (N^j) pos
        omega
      rw [pow_add,he,pow_succ,mul_comm]
      rcases sign with plus|minus
      · simp [plus]
      have hodd : Odd (N ^ j) := (odd minus).pow
      rw [minus,hodd.neg_one_pow]
  obtain ⟨e,h,he⟩ := ex
  refine ⟨e,h,?_⟩
  rw [pow_mul,he,← pow_mul,mul_comm,pow_mul,he]
  rcases sign with plus|minus
  · simp [plus]
  rw [minus]
  rcases Nat.even_or_odd j with ev|od
  · rw [ev.neg_one_pow,one_pow]
  rw [od.neg_one_pow,od.neg_one_pow]

end CatLib.Frobenius.Tower
