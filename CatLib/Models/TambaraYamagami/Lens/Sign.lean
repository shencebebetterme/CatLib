/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:40:26 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Surgery
public import CatLib.Algebra.Bicharacter.Torsion
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Group size, odd torsion and the sign from lens spaces -/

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

def Agree : Prop := ∀ j : ℕ, value χ τ j = value ψ σ j

namespace Agree
variable {χ ψ τ σ} (h : Agree χ ψ τ σ)
include h

theorem card : Fintype.card A = Fintype.card B := by
  have e := h 1
  rw [odd χ τ (by decide),odd ψ σ (by decide),torsion_one,torsion_one] at e
  simpa using e

theorem killed_eq {j : ℕ} (hj : Odd j) : torsion A j = torsion B j := by
  have e := h j
  rw [odd χ τ hj,odd ψ σ hj,← h.card,div_left_inj' (show 2 * (N) ≠ 0 from mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))] at e
  exact_mod_cast e

theorem even_eq (j : ℕ) :
    (torsion A (2*j) : ℂ) + spectrum χ τ j = torsion B (2*j) + spectrum ψ σ j := by
  have e := h (2*j)
  rwa [even,even,← h.card,div_left_inj' (show 2 * (N) ≠ 0 from mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))] at e

theorem two : (torsion A 2 : ℂ) - torsion B 2 = (N) * (σ - τ) := by
  have e := h.even_eq 1
  rw [spectrum_one,spectrum_one,← h.card,mul_one] at e
  linear_combination e

theorem spectrum_eq_of_sign (eq : τ = σ) {j : ℕ} (hj : Odd j) :
    spectrum χ τ j = spectrum ψ σ j := by
  have p := h.two
  rw [eq,sub_self,mul_zero,sub_eq_zero] at p
  have e := h.even_eq j
  have cop := Nat.coprime_two_left.mpr hj
  rwa [torsion_mul A cop,torsion_mul B cop,Nat.cast_mul,Nat.cast_mul,h.killed_eq hj,p,
    add_right_inj] at e

theorem opposite (ne : τ ≠ σ) : σ = -τ := by
  have u : (N) * τ ^ 2 = 1 := IsParameterPair.card_mul_sq (χ := χ)
  have v : (Fintype.card B : ℂ) * σ ^ 2 = 1 := IsParameterPair.card_mul_sq (χ := ψ)
  rw [← h.card] at v
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp
    (mul_left_cancel₀ (show (N) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (v.trans u.symm))).resolve_left ne.symm

theorem sign_of_odd_torsion {j : ℕ} (hj : Odd j) (big : 1 < torsion A j) : τ = σ := by
  by_contra ne
  have p := h.two
  rw [h.opposite ne] at p
  have e := h.even_eq j
  have cop := Nat.coprime_two_left.mpr hj
  rw [torsion_mul A cop,torsion_mul B cop,Nat.cast_mul,Nat.cast_mul,← h.killed_eq hj] at e
  have u : spectrum χ τ j - spectrum ψ σ j = 2 * spectrum χ τ 1 * (torsion A j : ℂ) := by
    rw [spectrum_one]
    linear_combination e - (torsion A j : ℂ) * p
  have f := norm_sub_le (spectrum χ τ j) (spectrum ψ σ j)
  rw [u,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_ofNat] at f
  have r (i : ℕ) (hi : Odd i) : ‖spectrum χ τ i‖^2 =
      (Fintype.card A : ℝ) * torsion A i := by exact_mod_cast spectrum_norm χ τ hi
  have t : ‖spectrum ψ σ j‖ ^ 2 = (Fintype.card A : ℝ) * torsion A j := by
    rw [h.card,h.killed_eq hj]
    exact_mod_cast spectrum_norm ψ σ hj
  have b : (1 : ℝ) < torsion A j := by exact_mod_cast big
  have l := r 1 (by decide)
  rw [torsion_one,Nat.cast_one,mul_one] at l
  have v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((r j hj).trans t.symm)
  rw [← v] at f
  have w : ‖spectrum χ τ 1‖ * torsion A j ≤ ‖spectrum χ τ j‖ := by linarith
  have a := pow_le_pow_left₀ (by positivity) w 2
  rw [mul_pow,l,r j hj] at a
  exact (not_lt_of_ge (le_of_mul_le_mul_left a (by positivity))) (by nlinarith)
end Agree

end CatLib.TambaraYamagami.Lens
