/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:31:38 +08:00
-/
module

public import CatLib.Models.SlTwo.Table
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grading.CategoricalBurnside
public import CatLib.FusionCategory.Braid.WeaklyGroupTheoretical
import Mathlib.NumberTheory.Niven

/-!
# Weak integrality and finite braid images at the exceptional sl₂ levels

The order of the squared quantum parameter is `k+2`. The dimension formula
makes its first cosine rational whenever the global FP dimension is integral.
Niven's theorem then leaves four levels. Their dimensions involve at most two
primes, so the categorical Burnside theorem implies solvability and hence
property F in every braided realization (quantum-topology R268).
-/

@[expose] public section
namespace CatLib.SlTwo
open CategoryTheory ArtinBraid

theorem level_of_integral_globalFPDim {k : ℕ} {z : ℤ} (h : (table k).globalFPDim = z) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < Real.pi / ((k : ℝ)+2) by positivity)
    (div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  rw [globalFPDim_eq, div_eq_iff (by positivity)] at h
  have hz : (z : ℝ) ≠ 0 := by
    intro e
    rw [e,zero_mul] at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : ∃ q : ℚ, Real.cos (((2 / ((k:ℚ)+2) : ℚ) : ℝ) * Real.pi) = q := by
    refine ⟨1 - ((k:ℚ)+2)/z, ?_⟩
    push_cast
    rw [show 2 / ((k:ℝ)+2) * Real.pi = 2 * (Real.pi / ((k:ℝ)+2)) by ring,
      Real.cos_two_mul_eq_one_sub]
    congr 1
    rw [eq_div_iff hz, mul_comm]
    exact h.symm
  have hh := niven_angle_div_pi_eq hc ⟨by positivity,
    (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℚ) k])⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  rcases hh with he|he|he|he|he <;> rw [div_eq_iff (by positivity)] at he
  · linarith
  · exact .inr (.inr (.inr (by exact_mod_cast (show (k:ℚ) = 4 by linarith))))
  · exact .inr (.inr (.inl (by exact_mod_cast (show (k:ℚ) = 2 by linarith))))
  · exact .inr (.inl (by exact_mod_cast (show (k:ℚ) = 1 by linarith)))
  · exact .inl (by exact_mod_cast (show (k:ℚ) = 0 by linarith))

theorem globalFPDim_two_primes {k : ℕ} (h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4) :
    ∃ a b : ℕ, (table k).globalFPDim = ((2 ^ a * 3 ^ b : ℕ) : ℝ) := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,0, by norm_num [globalFPDim_eq,Real.sin_pi_div_two]⟩
  · exact ⟨1,0, by norm_num [globalFPDim_eq,Real.sin_pi_div_three,div_pow, Real.sq_sqrt]⟩
  · exact ⟨2,0, by norm_num [globalFPDim_eq,Real.sin_pi_div_four,div_pow, Real.sq_sqrt]⟩
  · exact ⟨2,1, by norm_num [globalFPDim_eq,Real.sin_pi_div_six]⟩

variable (F : Type*) [Field F] [IsAlgClosed F] {C : Type*} [Category* C] [FusionCategory F C]
  {k : ℕ} (e : Weight k ≃ SimpleClass C) (ht : categoryTable F e = table k)

include ht

theorem weaklyIntegral_iff : IsWeaklyIntegralFusion (C := C) F ↔
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 := by
  unfold IsWeaklyIntegralFusion
  rw [← categoryTable_globalFPDim F e, ht]
  exact ⟨fun ⟨_, h⟩ => level_of_integral_globalFPDim h, fun h => by
    obtain ⟨a,b,d⟩ := globalFPDim_two_primes h
    exact ⟨(2 ^ a * 3 ^ b : ℕ), by simpa using d⟩⟩

variable [CharZero F]

theorem solvable_of_weaklyIntegral (h : IsWeaklyIntegralFusion (C := C) F) :
    IsSolvableFusion F C := by
  obtain ⟨a,b,d⟩ := globalFPDim_two_primes ((weaklyIntegral_iff F e ht).mp h)
  rw [← ht, categoryTable_globalFPDim] at d
  exact solvable_of_two_prime_dimension Nat.prime_two (by decide : Nat.Prime 3) d

theorem propertyF_of_weaklyIntegral [BraidedCategory C]
    (h : IsWeaklyIntegralFusion (C := C) F) : PropertyF C :=
  (weaklyGroupTheoretical_of_solvable F (solvable_of_weaklyIntegral F e ht h)).propertyF

omit ht [IsAlgClosed F] [CharZero F] in
private theorem not_integral_of_irrational {x : ℝ} (hx : Irrational x) (a : C)
    (ha : Simple a) (d : fusionFPDim F a = x) :
    ¬ IsIntegralFusion (C := C) F ∧ ∃ X : C, Simple X ∧ fusionFPDim F X = x := by
  refine ⟨fun h => ?_, a,ha,d⟩
  obtain ⟨z,hz⟩ := h a
  exact hx.ne_int z (d.symm.trans hz)

omit ht [CharZero F] in
theorem nonintegral_two (e₂ : Weight 2 ≃ SimpleClass C) (h₂ : categoryTable F e₂ = table 2) :
    ¬ IsIntegralFusion (C := C) F ∧
      ∃ X : C, Simple X ∧ fusionFPDim F X = Real.sqrt 2 := by
  refine not_integral_of_irrational F irrational_sqrt_two (e₂ 1).rep inferInstance ?_
  rw [← categoryTable_fpDim F e₂, h₂, fpDim_eq, qdim_eq_div_sin]
  norm_num
  rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring,
    Real.sin_pi_div_two, div_eq_iff (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (2:ℝ) ≥ 0)]

omit ht [CharZero F] in
theorem nonintegral_four (e₄ : Weight 4 ≃ SimpleClass C) (h₄ : categoryTable F e₄ = table 4) :
    ¬ IsIntegralFusion (C := C) F ∧
      ∃ X : C, Simple X ∧ fusionFPDim F X = Real.sqrt 3 := by
  have hi : Irrational (Real.sqrt 3) := by
    simpa using (by decide : Nat.Prime 3).irrational_sqrt
  refine not_integral_of_irrational F hi (e₄ 1).rep inferInstance ?_
  rw [← categoryTable_fpDim F e₄, h₄, fpDim_eq, qdim_eq_div_sin]
  norm_num
  rw [show Real.pi * 2 / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three]
  ring

end CatLib.SlTwo
