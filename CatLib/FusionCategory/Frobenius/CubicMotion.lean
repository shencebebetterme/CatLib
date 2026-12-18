/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:25:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeneratorSquareField

/-! # Squaring a Galois automorphism repeatedly

A point in an orbit of length three keeps moving under every
power of two. The even level-five table provides such a point.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius

def DyadicMotion (z : ℂ) : Prop :=
  ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ n : ℕ, (σ ^ (2 ^ n : ℕ)) z ≠ z

namespace DyadicMotion

theorem nonnatural {z : ℂ} (h : DyadicMotion z) (m : ℕ) : z ≠ m := by
  obtain ⟨σ,hσ⟩ := h
  rintro rfl
  exact hσ 0 (map_natCast _ _)

theorem mul_of_left {z t : ℂ} (ht : DyadicMotion t) (hz : ¬ DyadicMotion z) (ne : z ≠ 0) :
    DyadicMotion (z * t) := by
  obtain ⟨σ,hσ⟩ := ht
  unfold DyadicMotion at hz
  push Not at hz
  obtain ⟨n,fix⟩ := hz σ
  have stable (m : ℕ) : (σ ^ (2 ^ (n+m) : ℕ)) z = z := by
    induction m with
    | zero => exact fix
    | succ m ih =>
      rw [← Nat.add_assoc,pow_succ,pow_mul,pow_two,AlgEquiv.mul_apply,ih,ih]
  refine ⟨σ ^ (2 ^ n : ℕ),fun m eq => hσ (n+m) (mul_left_cancel₀ ne ?_)⟩
  rw [← pow_mul,← pow_add,map_mul,stable] at eq
  exact eq

private theorem cycle {t : ℂ} (σ : ℂ ≃ₐ[ℚ] ℂ) (move : σ t ≠ t)
    (eq : t^3 - t^2 - 2*t + 1 = 0) : σ (σ (σ t)) = t := by
  have e : σ t ^ 3 - σ t ^ 2 - 2 * σ t + 1 = 0 := by
    simpa [map_ofNat] using congrArg σ eq
  have roots : (σ t - t) * (σ t - (2-t^2)) * (σ t - (t^2-t-1)) = 0 := by
    linear_combination e - (-t^2 + t * σ t + 1) * eq
  rw [mul_assoc] at roots
  rcases mul_eq_zero.mp ((mul_eq_zero.mp roots).resolve_left (sub_ne_zero.mpr move)) with b|c
  · have h := sub_eq_zero.mp b
    have h₂ : σ (σ t) = t^2-t-1 := by
      rw [h,map_sub,map_ofNat,map_pow,h]
      linear_combination (-t-1)*eq
    rw [h₂,map_sub,map_sub,map_one,map_pow,h]
    linear_combination (t+1)*eq
  have h := sub_eq_zero.mp c
  have h₂ : σ (σ t) = 2-t^2 := by
    rw [h,map_sub,map_sub,map_one,map_pow,h]
    linear_combination (t-1)*eq
  rw [h₂,map_sub,map_ofNat,map_pow,h]
  linear_combination (1-t)*eq

theorem cubic {t : ℂ} (int : IsIntegral ℤ t) (eq : t^3 - t^2 - 2*t + 1 = 0) :
    DyadicMotion (t^2) := by
  have moved : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ t ≠ t := by
    by_contra! h
    obtain ⟨k,hk⟩ := integer_of_fixed_complex int h
    change (k : ℂ) = t at hk
    rw [← hk] at eq
    have e : k^3-k^2-2*k+1 = 0 := by exact_mod_cast eq
    have split : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    rcases split with h|h|h|h|h
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show k ≤ 0 by omega) (show 0 ≤ k^2-2 by nlinarith)]
    · subst k; norm_num at e
    · subst k; norm_num at e
    · subst k; norm_num at e
    nlinarith [mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k^2-k-2 by nlinarith)]
  obtain ⟨σ,h⟩ := moved
  have move (n : ℕ) : (σ ^ (2 ^ n : ℕ)) t ≠ t := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ,pow_mul,pow_two,AlgEquiv.mul_apply]
      intro fixed
      have e := cycle _ ih eq
      rw [fixed] at e
      exact ih e
  refine ⟨σ,fun n e => move n ?_⟩
  have c := cycle _ (move n) eq
  rw [map_pow] at e
  have sq : ((σ ^ (2 ^ n : ℕ)) t - t) * ((σ ^ (2 ^ n : ℕ)) t + t) = 0 := by
    linear_combination e
  have neg := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp sq).resolve_left (sub_ne_zero.mpr (move n)))
  rw [neg,map_neg,neg,neg_neg] at c
  exact c

end DyadicMotion
end CatLib.Frobenius
