/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:53:49 +08:00
-/
module

public import CatLib.Modular.VerlindeOver
public import CatLib.TensorCategory.Ribbon.Vafa.Channels

/-! # Gauss sums over the ground field (EGNO §8.15)

Applying the Hopf-link matrix twice to the twist-weighted dimension vector
yields the inverse-twist identity. Its vacuum component evaluates the product
of the two Gauss sums. This works even when the field has positive characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) k
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r
local notation "t" => twistScalar k r
local notation "D" => ∑ a : L, d a ^ 2

/-- Positive Gauss sum, with twists `θᵢ`. -/
abbrev positiveGaussSum : k := modularGaussSum k (Vafa.twistUnit k r) d

/-- Negative Gauss sum, with twists `θᵢ⁻¹`. -/
abbrev negativeGaussSum : k := ∑ i : L, (t i)⁻¹ * d i ^ 2

local notation "g" => positiveGaussSum k r
local notation "g₋" => negativeGaussSum k r

omit [Fintype (SimpleClass C)] in
/-- The ribbon twist is constant on dual pairs. -/
theorem ribbonTwist_dual_over (i : L) : t (fusionDualClass k i) = t i :=
  congrArg (fun z : kˣ => (z : k)) (Vafa.twistUnit_dual k r i)

omit [Fintype (SimpleClass C)] in
/-- The twist on the class of the unit is one. -/
theorem twistScalar_vacuum_over : t u = 1 := by
  let v := u
  exact twistScalar_eq_one_of_occurs k r (𝟙_ C) (twist_tensorUnit r.toBraidingTwist) v (by
    rw [(Linear.homCongr k (Iso.refl v.rep) (fusionUnitClassRepIso (C := C) k).symm).finrank_eq,
      finrank_endomorphism_simple_eq_one]
    decide)

omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
/-- The ribbon dimension of the vacuum is one. -/
theorem ribbonDimension_vacuum_over : d u = 1 := by
  let e := fusionUnitClassRepIso (C := C) k
  rw [← ribbonTrace_tensorUnit k r, ribbonTrace_id_eq_pivotalDimension]
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (pivotalDimension_iso r.toBraidingTwist.toPivotal e)

/-- EGNO 8.15.3 with the twist on the right hand side. -/
theorem sMatrix_positiveGaussSum (i : L) :
    ∑ j : L, S i j * t j * d j = g * (t i)⁻¹ * d i := by
  have nz : t i ≠ 0 := (Vafa.twistUnit k r i).ne_zero
  apply mul_left_cancel₀ nz
  have h := sMatrix_twist_dimension_sum_over k r i
  simp only [ribbonTrace_id_eq_ribbonSimpleDimensionOver] at h
  rw [show t i * (∑ j : L, S i j * t j * d j) = g * d i from h]
  field_simp

variable (hm : r.IsModular k)
include hm

/-- Apply `S` again to the twist sum and use `S² = D E`. -/
private theorem gaussSum_contraction (i : L) :
    g * (∑ j : L, S i j * (t j)⁻¹ * d j) = D * t i * d i := by
  calc
    _ = ∑ j : L, S i j * ∑ a : L, S j a * t a * d a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sMatrix_positiveGaussSum]
      ring
    _ = ∑ a : L, (S * S) i a * t a * d a := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      have flip (a : L) : i = fusionDualClass k a ↔ fusionDualClass k i = a := by
        constructor
        · rintro rfl
          exact fusionDualClass_involutive k a
        · rintro rfl
          exact (fusionDualClass_involutive k i).symm
      simp [sMatrix_square_over k r hm, flip, ite_mul,
        ribbonTwist_dual_over, ribbonSimpleDimension_dual_over]

/-- EGNO 8.15.4. The two Gauss sums multiply to the global dimension. -/
theorem positive_mul_negativeGaussSum : g * g₋ = D := by
  simpa only [negativeGaussSum, sMatrix_vacuum_over, twistScalar_vacuum_over,
    ribbonDimension_vacuum_over, one_mul, mul_one, sq, mul_left_comm, mul_assoc, mul_comm] using
    gaussSum_contraction k r hm u

/-- EGNO 8.15.5. The inverse-twist analogue of the balancing trace sum. -/
theorem sMatrix_negativeGaussSum (i : L) :
    ∑ j : L, S i j * (t j)⁻¹ * d j = g₋ * t i * d i := by
  have nz : g * g₋ ≠ 0 :=
    (positive_mul_negativeGaussSum k r hm).symm ▸ ribbonGlobalDimension_ne_zero_over k r hm
  apply mul_left_cancel₀ (left_ne_zero_of_mul nz)
  rw [gaussSum_contraction k r hm, ← positive_mul_negativeGaussSum k r hm]
  ring

/-- The entrywise modular relation `S T S = τ⁻ T⁻¹ S T⁻¹`, where the
translation `T` has inverse twists on its diagonal. -/
theorem sMatrix_inverseTwist_sMatrix_over (i j : L) :
    ∑ a : L, (S i a * (t a)⁻¹) * S a j = g₋ * (t i * S i j * t j) := by
  let n (l : L) := (fusionMultiplicity k i.rep j.rep l.rep : k)
  calc
    _ = ∑ a : L, (S a i * S a j) * (t a)⁻¹ :=
      Finset.sum_congr rfl fun a _ => by rw [r.sMatrix_comm k i a]; ring
    _ = ∑ a : L, ∑ l : L, n l * (S l a * (t a)⁻¹ * d a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sMatrix_product_over, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [r.sMatrix_comm k l a]
      dsimp [n]
      ring
    _ = ∑ l : L, n l * (g₋ * t l * d l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum, sMatrix_negativeGaussSum k r hm]
    _ = g₋ * (∑ l, n l * t l * d l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
      have h := sMatrix_balancing_sum_over k r i j
      simp only [ribbonTrace_id_eq_ribbonSimpleDimensionOver] at h
      rw [show (∑ l, n l * t l * d l) = t i * t j * S i j from h.symm]
      ring

end CatLib.FusionCenter
