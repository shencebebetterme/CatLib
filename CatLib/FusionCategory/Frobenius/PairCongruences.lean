/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:00:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ScaledPhase

/-! # A single sign from all products modulo a prime -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower

theorem sign_of_pair_congruences {ι : Type*} (f g : ι → ℤ)
    {l : ℕ} (prime : l.Prime) (pair : ∀ i j, (l : ℤ) ∣ f i * f j - g i * g j) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i, (l : ℤ) ∣ f i - ε * g i := by
  let : Fact l.Prime := ⟨prime⟩
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
    sub_eq_zero] at pair ⊢
  have sq (i : ι) : (f i : ZMod l) = g i ∨ (f i : ZMod l) = -g i :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [pow_two,pow_two]; exact pair i i)
  by_cases h : ∀ i, (g i : ZMod l) = 0
  · refine ⟨1,.inl rfl,fun i => ?_⟩
    simpa [h] using sq i
  push Not at h
  obtain ⟨i,hi⟩ := h
  rcases sq i with e|e
  · refine ⟨1,.inl rfl,fun j => mul_left_cancel₀ hi ?_⟩
    simpa [e] using pair i j
  refine ⟨-1,.inr rfl,fun j => mul_left_cancel₀ hi ?_⟩
  simpa [e] using congrArg Neg.neg (pair i j)

theorem gcd_prime_factors (a b : ℤ) {l : ℕ} (prime : l.Prime) :
    ∃ u v : ℤ, a = u * a.gcd b ∧ b = v * a.gcd b ∧
      (¬ (l : ℤ) ∣ u ∨ ¬ (l : ℤ) ∣ v) := by
  have one : ¬ (l : ℤ) ∣ 1 := fun h =>
    (Nat.prime_iff_prime_int.mp prime).not_isUnit (isUnit_of_dvd_one h)
  by_cases e : a.gcd b = 0
  · have z : ¬ (a ≠ 0 ∨ b ≠ 0) := by
      have u := Int.gcd_dvd_left a b
      have v := Int.gcd_dvd_right a b
      simp [e] at u v
      simp [u,v]
    push Not at z
    exact ⟨1,1,by simp [z],by simp [z],.inl one⟩
  obtain ⟨u,v,g,hu,hv⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero e)
  refine ⟨u,v,hu,hv,?_⟩
  by_contra! bad
  apply one
  have eq := Int.gcd_eq_gcd_ab u v
  rw [g,Int.natCast_one] at eq
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_left bad.1 _) (dvd_mul_of_dvd_left bad.2 _)

end CatLib.Frobenius.Tower
