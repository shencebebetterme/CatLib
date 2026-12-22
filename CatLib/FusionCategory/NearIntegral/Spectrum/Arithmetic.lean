/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:37:54 +08:00
-/
module

public import CatLib.FusionRing.Grading.PrimePower
public import Mathlib.Algebra.Squarefree.Basic

/-! # Squarefree obstruction to intermediate Galois eigenvalues -/

@[expose] public section
namespace CatLib.IsNearIntegralAt.Spectrum

theorem dvd_cast {a b : ℤ} (hb : b ≠ 0)
    (h : IsIntegral ℤ ((a : ℂ) / b)) : b ∣ a := by
  have rat : IsIntegral ℤ ((a : ℚ) / b) :=
    (isIntegral_ratCast_iff (K := ℂ)).mp (by simpa using h)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  change (z : ℚ) = (a : ℚ) / b at hz
  have eq := (eq_div_iff (by exact_mod_cast hb : (b : ℚ) ≠ 0)).mp hz
  have eq' : z * b = a := by exact_mod_cast eq
  exact ⟨z,by rw [mul_comm,eq']⟩

theorem dvd_squarefree {P Q Δ : ℤ} (sf : Squarefree Δ) (nz : Q ≠ 0)
    (h : IsIntegral ℤ ((Δ : ℂ) * ((P : ℂ) / Q) ^ 2)) : Q ∣ P := by
  have n : (Q : ℂ) ≠ 0 := by exact_mod_cast nz
  have d : Q ∣ Δ * P := by
    apply dvd_cast nz
    apply IsIntegral.of_pow (by decide : 0 < 2)
    convert (show IsIntegral ℤ (Δ : ℂ) from isIntegral_intCast _).mul h using 1
    push_cast
    ring
  obtain ⟨z,hz⟩ := d
  have dz : Δ ∣ z ^ 2 := by
    apply dvd_cast sf.ne_zero
    have e : (Δ : ℂ) * P = Q * z := by exact_mod_cast hz
    have u : (Δ : ℂ) ≠ 0 := by exact_mod_cast sf.ne_zero
    convert h using 1
    push_cast
    field_simp
    linear_combination -(Δ * (P : ℂ) + Q * z) * e
  obtain ⟨w,rfl⟩ := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dz
  exact ⟨w,mul_left_cancel₀ sf.ne_zero (by rw [hz]; ring)⟩

set_option maxHeartbeats 700000

theorem trace_ratio {L d e P Q Δ : ℂ} (l : L ≠ 0) (q : Q ≠ 0)
    (h : (1+L)^2 = Δ * L) (w : d*e = L*Q)
    (s : L*d^2 + e^2 = L*(1+L)*P) :
    L * (d/e)^2 + 2 + L⁻¹ * (e/d)^2 = Δ * (P/Q)^2 := by
  obtain ⟨nd,ne⟩ := mul_ne_zero_iff.mp (show d*e ≠ 0 by rw [w]; exact mul_ne_zero l q)
  calc
    _ = (L*d^2 + e^2)^2 / (L * (d*e)^2) := by field_simp; ring
    _ = _ := by rw [s,w,mul_pow,mul_pow L (1+L),h]; field_simp

theorem ratio_dvd {a b c m N : ℤ} {x y L : ℂ}
    (sf : Squarefree (m^2*N+4)) (q : a^2 + N*b*c ≠ 0)
    (bc : b+c = m*a) (add : x+y = m*(N : ℂ)) (prod : x*y = -(N : ℂ))
    (hl : L = 1 + m*x) (l : L ≠ 0)
    (i : IsIntegral ℤ (L * (((a : ℂ)+b*x)/(a+c*x))^2))
    (j : IsIntegral ℤ (L⁻¹ * (((a : ℂ)+c*x)/(a+b*x))^2)) :
    a^2 + N*b*c ∣ a^2 + N*b^2 := by
  apply dvd_squarefree sf q
  have u : x + L*y = 0 := by rw [hl]; linear_combination add + (m : ℂ)*prod
  have e : (a : ℂ)+c*x = L*(a+b*y) := by
    have v : (b : ℂ)+c = m*(a : ℂ) := by exact_mod_cast bc
    linear_combination x*v - (a : ℂ)*hl - (b : ℂ)*u
  have h : (1+L)^2 = ((m^2*N+4 : ℤ) : ℂ)*L := by
    push_cast
    rw [hl]
    linear_combination (m : ℂ)^2*(x*add-prod)
  have w : ((a : ℂ)+b*x)*(a+c*x) = L*((a^2+N*b*c : ℤ) : ℂ) := by
    rw [e,← mul_assoc,mul_comm _ L,mul_assoc]
    congr 1
    rw [show c = m*a-b by omega]
    push_cast
    linear_combination (a : ℂ)*b*add + (b : ℂ)^2*prod
  have s : L*((a : ℂ)+b*x)^2+(a+c*x)^2 = L*(1+L)*((a^2+N*b^2 : ℤ) : ℂ) := by
    rw [e]
    push_cast
    linear_combination L*((2*(a : ℂ)*b+b^2*(x+y))*u - b^2*(1+L)*prod)
  rw [← trace_ratio l (by exact_mod_cast q) h w s]
  exact (i.add (by exact_mod_cast (show IsIntegral ℤ ((2:ℤ) : ℂ) from isIntegral_intCast _))).add j

theorem ratio_extreme {a b c N : ℤ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : 0 < N)
    (u : a^2 + N*b*c ∣ a^2 + N*b^2) (v : a^2 + N*c*b ∣ a^2 + N*c^2) :
    b = 0 ∨ c = 0 ∨ b = c := by
  by_contra! h
  obtain ⟨nb,nc,ne⟩ := h
  have lb := Int.le_of_dvd (show 0 < a^2 + N*b^2 by positivity) u
  have lc := Int.le_of_dvd (show 0 < a^2 + N*c^2 by positivity) v
  rcases ne.lt_or_gt with lt|lt
  · nlinarith [mul_pos (mul_pos n (lt_of_le_of_ne hb (Ne.symm nb))) (sub_pos.mpr lt)]
  · nlinarith [mul_pos (mul_pos n (lt_of_le_of_ne hc (Ne.symm nc))) (sub_pos.mpr lt)]

end CatLib.IsNearIntegralAt.Spectrum
