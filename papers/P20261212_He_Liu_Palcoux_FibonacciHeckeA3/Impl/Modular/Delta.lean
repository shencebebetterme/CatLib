/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Galois
public import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-! # Integral coordinates of the last two twist-one columns

The two columns are interchanged exactly when the quadratic radical
changes sign. Their difference divided by that radical has integral
coordinates after multiplication by 15. The entry at 9 is even because
the midpoint of the scaled entries there is the integer 6.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Modular.Datum
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable (a : Datum)
local notation "r" => (2 * (φ : ℂ) - 1)

def delta (i : Label) : ℂ := (15 / r) * (a.S i 9 - a.S i 10)

private theorem radical_sq : r^2 = 5 := by
  have e : (φ : ℂ)^2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  linear_combination 4 * e

private theorem radical_ne : r ≠ 0 := by
  intro z
  have t := radical_sq
  rw [z] at t
  norm_num at t

private theorem first_value : col 0 (twistOne 5) = 6 - 2 * r := by
  rw [col_eq]
  norm_num [twistOne,scaledSKey]
  ring

private theorem second_value : col 0 (twistOne 6) = 6 + 2 * r := by
  rw [col_eq]
  norm_num [twistOne,scaledSKey]
  ring

theorem delta_fixed (σ : ℂ ≃ₐ[ℚ] ℂ) (i : Label) : σ (a.delta i) = a.delta i := by
  have e : (σ r)^2 = r^2 := by rw [← map_pow,radical_sq,map_ofNat]
  rw [delta,map_mul,map_div₀,map_ofNat,map_sub σ (a.S i 9) (a.S i 10)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
  · have f : σ (a.S i 9) = a.S i 9 := a.image σ 5 5
      (by rw [first_value,map_sub,map_mul,map_ofNat,map_ofNat,h]) i
    have g : σ (a.S i 10) = a.S i 10 := a.image σ 6 6
      (by rw [second_value,map_add,map_mul,map_ofNat,map_ofNat,h]) i
    rw [h,f,g]
  · have f : σ (a.S i 9) = a.S i 10 := a.image σ 5 6
      (by rw [first_value,second_value,map_sub,map_mul,map_ofNat,map_ofNat,h]; ring) i
    have g : σ (a.S i 10) = a.S i 9 := a.image σ 6 5
      (by rw [first_value,second_value,map_add,map_mul,map_ofNat,map_ofNat,h]; ring) i
    rw [h,f,g,div_neg]
    ring

private theorem radical_integral : IsIntegral ℤ r := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [radical_sq]
  simpa using (isIntegral_intCast 5 : IsIntegral ℤ ((5 : ℤ) : ℂ))

private theorem scaled_integral (i j : Label) (hj : j = 9 ∨ j = 10) :
    IsIntegral ℤ (15 * a.S i j) := by
  have hφ : IsIntegral ℤ (φ : ℂ) := by
    have z := a.prim.isIntegral (by decide)
    rw [a.emb]
    exact ((isIntegral_one).add (z.pow 12)).add (z.pow 48)
  have d : IsIntegral ℤ (15 * a.S j 0) ∧ a.S j 0 ≠ 0 := by
    rcases hj with rfl | rfl
    · have e := a.vacuum (twistOne 5)
      rw [first_value] at e
      change 60 * a.S 9 0 = _ at e
      constructor
      · rw [show 15 * a.S 9 0 = 2 - (φ : ℂ) by linear_combination e / 4]
        exact (show IsIntegral ℤ (2 : ℂ) by simpa using
          (isIntegral_intCast 2 : IsIntegral ℤ ((2 : ℤ) : ℂ))).sub hφ
      intro z
      have t : r = 3 := by linear_combination e / 2 - 30 * z
      have q := radical_sq
      rw [t] at q
      norm_num at q
    · have e := a.vacuum (twistOne 6)
      rw [second_value] at e
      change 60 * a.S 10 0 = _ at e
      constructor
      · rw [show 15 * a.S 10 0 = 1 + (φ : ℂ) by linear_combination e / 4]
        exact isIntegral_one.add hφ
      intro z
      have t : r = -3 := by linear_combination -e / 2 + 30 * z
      have q := radical_sq
      rw [t] at q
      norm_num at q
  rw [a.symm i j,show 15 * a.S j i = (15 * a.S j 0) * (a.S j i / a.S j 0) by field_simp [d.2]]
  exact d.1.mul (a.integral j i)

private theorem integer_quotient (x : ℂ) (fixed : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ x = x)
    (integral : IsIntegral ℤ (x * r)) : ∃ b : ℤ, x = (b : ℂ) := by
  have p := integral.mul radical_integral
  rw [mul_assoc,← sq,radical_sq] at p
  have q := integral.pow 2
  rw [mul_pow,radical_sq] at q
  obtain ⟨u,hu⟩ := integer_of_fixed_complex p (by intro σ; rw [map_mul,fixed,map_ofNat])
  obtain ⟨v,hv⟩ := integer_of_fixed_complex q (by intro σ; rw [map_mul,map_pow,fixed,map_ofNat])
  have div : (5 : ℤ) ∣ u^2 := by
    refine ⟨v,?_⟩
    have t : (u : ℂ)^2 = 5 * v := by rw [hu,hv]; ring
    exact_mod_cast t
  have prime : Prime (5 : ℤ) := by norm_num
  obtain ⟨b,hb⟩ := prime.dvd_of_dvd_pow div
  rw [hb,Int.cast_mul,Int.cast_ofNat] at hu
  exact ⟨b,by linear_combination -hu / 5⟩

theorem delta_mul (i : Label) :
    a.delta i * r = 15 * a.S i 9 - 15 * a.S i 10 := by
  rw [delta,mul_right_comm,div_mul_cancel₀ _ radical_ne,mul_sub]

theorem delta_int (i : Label) : ∃ b : ℤ, a.delta i = (b : ℂ) := by
  apply integer_quotient _ (fun σ => a.delta_fixed σ i)
  rw [a.delta_mul]
  exact (a.scaled_integral i 9 (.inl rfl)).sub (a.scaled_integral i 10 (.inr rfl))

theorem even (sm : ∀ i, 60 * (a.S i 9 + a.S i 10) = col 5 i + col 6 i) :
    ∃ b : ℤ, a.delta 9 = 2 * (b : ℂ) := by
  have s : 60 * (a.S 9 9 + a.S 9 10) = 48 := by
    rw [sm,col_eq,col_eq]
    norm_num [scaledSKey]
    ring
  have h : a.delta 9 / 2 * r = 15 * a.S 9 9 - 6 := by
    linear_combination a.delta_mul 9 / 2 - s / 8
  obtain ⟨b,hb⟩ := integer_quotient (a.delta 9 / 2)
    (by intro σ; rw [map_div₀,a.delta_fixed,map_ofNat])
    (by rw [h]; exact (a.scaled_integral 9 9 (.inl rfl)).sub (by
      simpa using (isIntegral_intCast 6 : IsIntegral ℤ ((6 : ℤ) : ℂ))))
  exact ⟨b,by linear_combination 2 * hb⟩

end CatLib.MoritaClassification.Modular.Datum
