/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:38:03 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.RefinementSpace
public import CatLib.Models.TambaraYamagami.Symbols

/-! # Gauss spectrum of the Tambara–Yamagami parameters -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open Bicharacter
open scoped Classical ComplexConjugate
attribute [local instance] Bicharacter.refinementCount
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ) (τ σ : ℂ)
    [IsParameterPair χ τ] [IsParameterPair ψ σ]
local notation "N" => (Fintype.card A : ℂ)

/-- The squared twist of a defect label. For τ = ν/√|A| this is νγ(q). -/
def square (q : Refinements χ) : ℂ := τ * (∑ a, (q.val a : ℂ))

def spectrum (j : ℕ) : ℂ := ∑ q : Refinements χ, square χ τ q ^ j

theorem square_unit (q : Refinements χ) : ‖square χ τ q‖ = 1 := by
  have t : (N) * τ ^ 2 = 1 := IsParameterPair.card_mul_sq (χ := χ)
  have h : (‖gauss q.val 1‖ : ℂ) ^ 2 = (N) := by
    simpa using q.property.norm_gauss (n := 1) (by decide)
  have s : (‖τ‖ : ℂ) ^ 2 * (N) = 1 := by
    have e := congrArg norm t
    rw [norm_mul, norm_pow,Complex.norm_natCast,norm_one,mul_comm] at e
    exact_mod_cast e
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have z : (‖square χ τ q‖ : ℂ) ^ 2 = 1 := by
    have a : square χ τ q = τ * gauss q.val 1 := by simp [square,gauss]
    rw [a,norm_mul,Complex.ofReal_mul,mul_pow,h,s]
  rw [one_pow]
  exact_mod_cast z

theorem square_shift (q : Refinements χ) (x : A) :
    square χ τ (parameters χ q x) = square χ τ q / (q.val x : ℂ) := by
  change square χ τ (shift χ q x) = _
  rw [square,shift_sum,square,mul_div_assoc]

theorem spectrum_eq (q : Refinements χ) (j : ℕ) :
    spectrum χ τ j = ∑ a, (square χ τ q / (q.val a : ℂ)) ^ j := by
  rw [spectrum,← (parameters χ q).sum_comp]
  simp_rw [square_shift]

theorem spectrum_conj (q : Refinements χ) (j : ℕ) :
    spectrum χ τ j = square χ τ q ^ j * conj (gauss q.val j) := by
  rw [spectrum_eq χ τ q,gauss,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : (q.val a : ℂ) * conj (q.val a : ℂ) = 1 := by
    rw [Complex.mul_conj',q.property.norm,Complex.ofReal_one,one_pow]
  rw [div_pow,div_eq_mul_inv,← inv_pow,inv_eq_of_mul_eq_one_right e,map_pow]

theorem spectrum_norm {j : ℕ} (hj : Odd j) :
    (‖spectrum χ τ j‖ : ℂ)^2 = (N) * torsion A j := by
  let q : Refinements χ := Classical.indefiniteDescription _ (exists_refinement χ)
  rw [spectrum_conj χ τ q,norm_mul,norm_pow,square_unit,one_pow,one_mul,
    Complex.norm_conj,q.property.norm_gauss hj]

theorem spectrum_ne_zero {j : ℕ} (hj : Odd j) : spectrum χ τ j ≠ 0 := by
  intro h
  have e := spectrum_norm χ τ hj
  rw [h,norm_zero,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0)] at e
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr (torsion_pos j).ne')) e.symm

theorem spectrum_one : spectrum χ τ 1 = (N) * τ := by
  let q : Refinements χ := Classical.indefiniteDescription _ (exists_refinement χ)
  rw [spectrum_conj χ τ q,pow_one,show square χ τ q = τ * gauss q.val 1 by simp [square,gauss],
    mul_assoc,Complex.mul_conj',q.property.norm_gauss (by decide : Odd 1),torsion_one]
  simp [mul_comm]

end CatLib.TambaraYamagami.Lens
