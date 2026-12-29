/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:35:07 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Support
public import CatLib.Modular.CongruenceGaloisWord

/-! # Combining estimates on complementary subspaces

The orthogonal splitting at a two-primary level turns separate estimates
on its two parts into a maximum of constants, as in Palcoux,
*Grothendieck rings of rank 5*, Lemma 5.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate
variable {N : ℕ} [NeZero N]
local notation "R" => ZMod N

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V))
local notation "S" => inversion R

theorem split_norm_le (d : ℕ) (w v : V) {s K : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ K)
    (x y : ℂ)
    (hx : s * ‖x‖ ≤ K * (‖lowerProjection ρ d w‖ * ‖lowerProjection ρ d v‖))
    (hy : s * ‖y‖ ≤ K * (‖w - lowerProjection ρ d w‖ * ‖v - lowerProjection ρ d v‖)) :
    s * ‖x+y‖ ≤ K * (‖w‖ * ‖v‖) := by
  let a := lowerProjection ρ d w
  let b := lowerProjection ρ d v
  have cs : ‖a‖ * ‖b‖ + ‖w-a‖ * ‖v-b‖ ≤ ‖w‖ * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ← lowerProjection_pythagoras ρ d w, ← lowerProjection_pythagoras ρ d v]
    change (‖a‖*‖b‖ + ‖w-a‖*‖v-b‖)^2 ≤
      (‖a‖^2+‖w-a‖^2)*(‖b‖^2+‖v-b‖^2)
    nlinarith only [sq_nonneg (‖a‖*‖v-b‖ - ‖b‖*‖w-a‖)]
  calc
    _ ≤ s * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left (norm_add_le x y) hs
    _ ≤ K * (‖a‖ * ‖b‖ + ‖w-a‖ * ‖v-b‖) := by rw [mul_add, mul_add]; exact add_le_add hx hy
    _ ≤ _ := mul_le_mul_of_nonneg_left cs hk

variable {ρ} {χ ψ : DirichletCharacter ℂ N} {v w : V}

theorem UpperType.inversion_bound (hv : UpperType ρ χ 1 v) (hw : UpperType ρ ψ 1 w) :
    Real.sqrt χ.conductor * ‖inner ℂ w (ρ S v)‖ ≤ ‖w‖ * ‖v‖ := by
  have h := inversion_coefficient_sq_le ρ χ 1 v w hv.fixed hw.fixed hv.eigen
  rw [one_pow, Nat.gcd_one_right, Nat.cast_one, ← mul_div_assoc, mul_one,
    ← mul_div_assoc] at h
  have pos : 0 < (χ.conductor:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt pos.le, mul_comm]
  exact (le_div_iff₀ pos).mp h

/-- Matrix coefficient of modular inversion at a unit upper parameter. -/
theorem UpperType.unit_twist_word (hv : UpperType ρ χ 1 v) (hw : UpperType ρ ψ 1 w)
    (u : Rˣ) :
    inner ℂ w (ρ S (ρ (upper (u:R)) (ρ S v))) = χ u * inner ℂ w (ρ S v) := by
  have he := congrArg (fun g : SL(2,R) => ρ g v) (diagonal_word u⁻¹)
  rw [diagonal_mul_inversion] at he
  simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, inv_inv, hv.upper_fixed,
    hv.eigen, map_smul] at he
  have eq := (ρ (upper (↑u⁻¹:R))).inner_map_map w (ρ S (ρ (upper (u:R)) (ρ S v)))
  rw [hw.upper_fixed, he, inner_smul_right] at eq
  exact eq.symm

end CatLib.CongruenceProjection
