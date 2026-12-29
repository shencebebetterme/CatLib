/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:40:51 +08:00
-/
module

public import CatLib.Modular.RealizationObstruction
public import CatLib.Modular.DatumBalancing
public import CatLib.FusionRing.BasedRingPowers

/-! # The rank-two indicator test

With vacuum row `(1,d)` and fusion rule `x² = 1 + m x`, the projective
relations determine the second indicator as `d(d²-2)`. Its square is
one precisely for the two possible fusion rules `m = 0,1`.
This computation works directly with abstract modular data.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
variable {I : Type*} [Fintype I] [DecidableEq I] (D : ModularDatum ℂ I)
  (hr : Fintype.card I = 2) {x : I} (hx : x ≠ D.vacuum)

local notation "o" => D.vacuum
local notation "d" => D.S o x
local notation "t" => Units.val ((D.T x)⁻¹)
local notation "m" => D.based.coeff x x x

include hr hx

theorem rankTwo_labels : (Finset.univ : Finset I) = {o, x} := by
  refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
  simp [hr, hx.symm]

theorem rankTwo_dual : D.based.dual x = x := by
  have h : D.based.dual x ∈ ({o, x} : Finset I) := by rw [← D.rankTwo_labels hr hx]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at h
  refine h.resolve_left fun he => ?_
  have t0 := D.based.tau_mul o x
  rw [he, D.vacuum_basis, one_mul, D.based.tau_eq_unit_coord D.vacuum_basis,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hx.symm,
    ite_eq_left rfl] at t0
  contradiction

theorem rankTwo_diagonal : D.S x x = -1 := by
  have h := D.sMatrix_square o x
  rw [Matrix.mul_apply, D.rankTwo_labels hr hx, Finset.sum_pair hx.symm, D.dim_vacuum,
    D.rankTwo_dual hr hx, ite_eq_right hx.symm] at h
  apply mul_left_cancel₀ (D.dim_ne_zero x)
  linear_combination h

theorem rankTwo_constant : D.based.coeff x x o = 1 := by
  change D.based.basis.coord o _ = _
  rw [← D.based.tau_eq_unit_coord D.vacuum_basis, D.based.tau_mul, D.rankTwo_dual hr hx,
    ite_eq_left rfl]

theorem rankTwo_dimension : d ^ 2 = 1 + (m : ℂ) * d := by
  have h := D.normalizedFusionCharacter x x o
  rw [D.rankTwo_labels hr hx, Finset.sum_pair hx.symm, D.rankTwo_constant hr hx,
    D.dim_vacuum, D.symmetric.apply o x, div_one, Int.cast_one, one_mul] at h
  exact (pow_two d).trans h.symm

theorem rankTwo_twist : t ^ 2 + (m : ℂ) * d * t + 1 = 0 := by
  have h := D.balancing x x
  rw [D.rankTwo_labels hr hx, Finset.sum_pair hx.symm, D.rankTwo_constant hr hx,
    D.rankTwo_diagonal hr hx, D.dim_vacuum, D.T_vacuum, inv_one, Units.val_one, Int.cast_one] at h
  linear_combination -h

omit hr hx in
private theorem indicator_algebra {δ z c : ℂ} (ht : z ≠ 0)
    (hd : δ ^ 2 = 1 + c * δ) (he : z ^ 2 + c * δ * z + 1 = 0)
    (hn : 1 + δ ^ 2 ≠ 0) :
    ((z⁻¹) ^ 2 * δ + (z ^ 2 * δ + c * (δ*δ))) / (1 + δ ^ 2) = δ * (δ ^ 2 - 2) := by
  have ht' : z + z⁻¹ = 1 - δ ^ 2 := by
    apply mul_left_cancel₀ ht
    linear_combination he + z * hd + mul_inv_cancel₀ ht
  apply (div_eq_iff hn).mpr
  linear_combination δ * (z + z⁻¹ + (1 - δ^2)) * ht' - 2*δ*mul_inv_cancel₀ ht - δ*hd

/-- The label test is a cubic polynomial in the vacuum entry. -/
theorem rankTwo_indicator : D.indicator 2 x = d * (d ^ 2 - 2) := by
  have hn := D.globalDimension_ne_zero
  rw [D.rankTwo_labels hr hx, Finset.sum_pair hx.symm, D.dim_vacuum, one_pow] at hn
  have h₀ : D.based.coeff o o x = 0 := by
    simp [PositiveBasis.coeff, D.vacuum_basis, show D.based.basis.repr 1 x = 0 from by
      rw [← D.vacuum_basis, Module.Basis.repr_self, Finsupp.single_eq_of_ne hx]]
  have h₁ : D.based.coeff o x x = 1 := by simp [PositiveBasis.coeff, D.vacuum_basis]
  have h₂ : D.based.coeff x o x = 1 := by simp [PositiveBasis.coeff, D.vacuum_basis]
  have nz : t ≠ 0 := ((D.T x)⁻¹).ne_zero
  have hm : (((m).toNat : ℕ) : ℂ) = (m : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ m from D.based.mul_nonneg _ _ _)
  unfold indicator ModularData.bantaySum
  simp only [D.rankTwo_labels hr hx, Finset.sum_pair hx.symm, h₀, h₁, h₂, hm,
    Int.toNat_zero, Int.toNat_one, Nat.cast_zero, Nat.cast_one, D.dim_vacuum, D.T_vacuum,
    inv_one, Units.val_one, one_mul, mul_one, one_div, div_one, div_self nz,
    one_pow, zero_add]
  exact indicator_algebra nz (D.rankTwo_dimension hr hx) (D.rankTwo_twist hr hx) hn

/-- The two allowed fusion coefficients are forced by the indicator sign. -/
theorem rankTwo_indicator_sq_iff :
    D.indicator 2 x ^ 2 = 1 ↔ m = 0 ∨ m = 1 := by
  rw [D.rankTwo_indicator hr hx]
  have hd := D.rankTwo_dimension hr hx
  have hn : 0 ≤ m := D.based.mul_nonneg _ _ _
  have factor : (d * (d ^ 2 - 2)) ^ 2 - 1 =
      (d ^ 2 - 1) * (d ^ 2 * ((m : ℂ)^2 - 1)) := by
    linear_combination (d ^ 2 - 1) * (d ^ 2 - 1 + m * d) * hd
  rw [← sub_eq_zero, factor, show d ^ 2 - 1 = (m : ℂ) * d by linear_combination hd]
  simp only [mul_eq_zero, D.dim_ne_zero x, or_false, pow_eq_zero_iff (by decide : 2 ≠ 0),
    false_or, sub_eq_zero, Int.cast_eq_zero]
  rw [show (m : ℂ)^2 = 1 ↔ m^2 = 1 by norm_cast]
  rw [sq_eq_one_iff]
  omega

end CatLib.ModularDatum
