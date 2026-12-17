/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:26:57 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryThreeRoots
import Mathlib.Tactic.FieldSimp

/-! # Exchanging the two unipotent subgroups of SU₃

A nonidentity lower root element together with the upper root group
gives an antidiagonal element by elementary elimination. Its conjugation
action exchanges the two unipotent subgroups.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Three

open Matrix Subgroup
open scoped Matrix MatrixGroups

variable {F : Type*} [Field F] [StarRing F]

/-- Multiplier of the first coordinate under the antidiagonal element. -/
def scale (b : F) : F := star b ^ 2 / b

theorem scale_norm {b : F} (n : b ≠ 0) : star (scale b) * scale b = star b * b := by
  have sn := star_ne_zero.mpr n
  rw [scale,star_div₀,star_pow,star_star]
  field_simp

theorem Root.scaled {x y : F} (h : Root x y) (s : F) :
    Root (s*x) (star s*s*y) := by
  unfold Root at *
  rw [star_mul,star_mul,star_star,star_mul]
  linear_combination star s * s * h

theorem Root.unscale {x y b : F} (h : Root x y) (n : b ≠ 0) :
    ∃ z t : F, Root z t ∧ scale b * z = x ∧ star b * b * t = y := by
  have sn := star_ne_zero.mpr n
  have c : scale b ≠ 0 := div_ne_zero (pow_ne_zero 2 sn) n
  refine ⟨_,_,h.scaled (scale b)⁻¹,by rw [← mul_assoc,mul_inv_cancel₀ c,one_mul],?_⟩
  rw [star_inv₀,← mul_inv,scale_norm n,← mul_assoc,mul_inv_cancel₀ (mul_ne_zero sn n),one_mul]

private theorem Root.left {a b : F} (h : Root a b) (n : b ≠ 0) :
    Root (a/b) (1/star b) := by
  have sn := star_ne_zero.mpr n
  unfold Root at *
  rw [star_div₀,star_one,star_star,star_div₀]
  field_simp
  linear_combination h

private theorem Root.right {a b : F} (h : Root a b) (n : b ≠ 0) :
    Root (a/star b) (1/star b) := by
  have sn := star_ne_zero.mpr n
  unfold Root at *
  rw [star_div₀,star_one,star_star,star_div₀,star_star]
  field_simp
  linear_combination h

set_option maxHeartbeats 500000 in
private theorem flip_matrix {a b : F} (h : Root a b) (n : b ≠ 0) :
    (upper (a/b) (1/star b) * lower a b * upper (a/star b) (1/star b)).val =
      !![0,0,1/star b; 0,-star b/b,0; b,0,0] := by
  have sn := star_ne_zero.mpr n
  unfold Root at h
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul]
  have e₁ : 1 + (star a / star b * a + (star b)⁻¹ * b) = 0 := by
    field_simp
    linear_combination h
  have e₂ : -(star a / star b) + (star b)⁻¹ * star a = 0 := by field_simp; ring
  have e₃ : 1 + a / b * star a = -star b / b := by
    field_simp
    linear_combination h
  simp [upper,lower,star_div₀,n,e₁,e₂,e₃]
  repeat' constructor
  all_goals field_simp
  all_goals first | ring1 | linear_combination h

/-- Conjugation by an antidiagonal element obtained inside the given subgroup. -/
theorem flip {H : Subgroup SL(3,F)} (up : ∀ x y : F, Root x y → upper x y ∈ H)
    {a b : F} (h : Root a b) (n : b ≠ 0) (lo : lower a b ∈ H) :
    ∃ g ∈ H, ∀ x y : F, g * upper x y * g⁻¹ = lower (scale b * x) (star b * b * y) := by
  have sn := star_ne_zero.mpr n
  refine ⟨_,H.mul_mem (H.mul_mem (up _ _ (h.left n)) lo) (up _ _ (h.right n)),?_⟩
  intro x y
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul,flip_matrix h n,SpecialLinearGroup.coe_mul,flip_matrix h n]
  simp [upper,lower,scale,star_div₀]
  repeat' constructor
  all_goals field_simp

theorem opposite {H : Subgroup SL(3,F)} (up : ∀ x y : F, Root x y → upper x y ∈ H)
    {a b : F} (h : Root a b) (n : b ≠ 0) (lo : lower a b ∈ H) :
    ∀ x y : F, Root x y → lower x y ∈ H := by
  obtain ⟨g,hg,eq⟩ := flip up h n lo
  intro x y r
  obtain ⟨z,t,k,rfl,rfl⟩ := r.unscale n
  rw [← eq]
  exact H.mul_mem (H.mul_mem hg (up z t k)) (H.inv_mem hg)

end CatLib.Unitary.Three
