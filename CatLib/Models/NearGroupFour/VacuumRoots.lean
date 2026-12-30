/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:53:35 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Shape
import CatLib.NumberTheory.FixedIntegers

/-! # Galois parameters of the two near-group rows of order four -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
open Polynomial
set_option maxHeartbeats 650000

/-- The exceptional vacuum coefficient of the positive realization. -/
def positiveVacuum : ℂ := ((Real.sqrt 2 : ℂ) - 1) / 2

private theorem square_two : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem vacuum_square : positiveVacuum ^ 2 + positiveVacuum = (4:ℂ)⁻¹ := by
  unfold positiveVacuum
  linear_combination square_two / 4

theorem vacuum_choices (t : ℂ) :
    t ^ 2 + t = (4:ℂ)⁻¹ ↔ t = positiveVacuum ∨ t = -1 - positiveVacuum := by
  constructor
  · intro eq
    have q : (t-positiveVacuum)*(t-(-1-positiveVacuum)) = 0 := by
      linear_combination eq - vacuum_square
    exact (mul_eq_zero.mp q).imp sub_eq_zero.mp sub_eq_zero.mp
  rintro (rfl|rfl)
  · exact vacuum_square
  · linear_combination vacuum_square

theorem vacuum_distinct : positiveVacuum ≠ -1 - positiveVacuum := by
  intro eq
  have u : (Real.sqrt 2 : ℂ) = 0 := by
    unfold positiveVacuum at eq
    linear_combination eq
  have sq := square_two
  norm_num [u] at sq

private theorem flip : ∃ σ : ℂ ≃+* ℂ, σ (Real.sqrt 2) = -(Real.sqrt 2 : ℂ) := by
  by_contra! avoid
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : σ (Real.sqrt 2) = (Real.sqrt 2 : ℂ) := by
    have sq : σ (Real.sqrt 2) ^ 2 = (Real.sqrt 2 : ℂ) ^ 2 := by
      rw [← map_pow,square_two,map_ofNat]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_right (avoid σ.toRingEquiv)
  have int : IsIntegral ℤ (Real.sqrt 2 : ℂ) := by
    refine ⟨X^2 - C 2,monic_X_pow_sub_C _ (by decide),?_⟩
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,square_two]
    norm_num
  obtain ⟨n,r⟩ := integer_of_fixed_complex int fixed
  have sq := square_two
  rw [← r] at sq
  have eq : n ^ 2 = 2 := by exact_mod_cast sq
  by_cases k : n ≤ 1
  · by_cases l : n ≥ -1 <;> nlinarith
  · nlinarith

theorem loop_irrational (δ : ℂ) (h : δ^2 = 4 * δ + 4) (q : ℚ) : δ ≠ (q:ℂ) := by
  intro eq
  obtain ⟨σ,u⟩ := flip
  have e : σ δ = δ := by rw [eq,map_ratCast]
  have r : (δ / 2 - 1)^2 = (Real.sqrt 2:ℂ)^2 := by
    rw [square_two]
    linear_combination h / 4
  have fix : σ (Real.sqrt 2) = (Real.sqrt 2 : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp r with a|a
    · rw [← a,map_sub,map_div₀,map_ofNat,map_one,e]
    · rw [show (Real.sqrt 2 : ℂ) = -(δ / 2 - 1) by linear_combination a,
        map_neg,map_sub,map_div₀,map_ofNat,map_one,e]
  rw [u] at fix
  have z : (Real.sqrt 2 : ℂ) = 0 := by linear_combination -fix / 2
  have sq := square_two
  norm_num [z] at sq

theorem exists_automorphism {t z : ℂ} (mass : t ^ 2 + t = (4:ℂ)⁻¹)
    (phase : z ^ 2 = -1) : ∃ σ : ℂ ≃+* ℂ, σ positiveVacuum = t ∧ σ Complex.I = z := by
  have ex : ∃ σ : ℂ ≃+* ℂ, σ positiveVacuum = t := by
    rcases (vacuum_choices _).mp mass with rfl|rfl
    · exact ⟨RingEquiv.refl _,rfl⟩
    obtain ⟨σ,u⟩ := flip
    refine ⟨σ,?_⟩
    simp only [positiveVacuum,map_div₀,map_sub,map_one,map_ofNat,u]
    ring
  obtain ⟨σ,h⟩ := ex
  by_cases same : σ Complex.I = z
  · exact ⟨σ,h,same⟩
  refine ⟨σ.trans starRingAut,?_,?_⟩
  · change star (σ positiveVacuum) = t
    rw [h]
    rcases (vacuum_choices _).mp mass with rfl|rfl <;> simp [positiveVacuum]
  · change star (σ Complex.I) = z
    have sq : σ Complex.I ^ 2 = z ^ 2 := by
      rw [← map_pow,Complex.I_sq,map_neg,map_one,phase]
    rw [(sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left same]
    rw [← Complex.I_sq] at phase
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp phase with rfl|rfl <;> simp

end CatLib.NearGroupFour
