/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:15:40 +08:00
-/
module

public import CatLib.Modular.ProjectiveActionOver
public import CatLib.FusionCategory.Indicators.FrobeniusSchur
public import CatLib.ModularFunctor.SurfaceInvariants

/-! # Torus involution and framed unknot normalization

Bantay's trace identity for the elliptic involution uses the pivotal
transpose on each simple. For the first Kirby move we compute both
signature corrections with the same choice of square root of dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix
open scoped Classical

section Involution
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "S" => r.sMatrix ℂ
local notation "D" => ∑ i : SimpleClass C, ribbonSimpleDimensionOver ℂ r i ^ 2
local notation "P" => r.toBraidingTwist.toPivotal

include hm

/-- Bantay, equation (9) and its following diagonal identity. The square
of the normalized torus generator detects self-duality, including both
signs of the pivotal transpose. -/
theorem torus_involution_entry {δ : ℂ} (hδ : δ ^ 2 = D) (i : SimpleClass C) :
    ((δ⁻¹ • S) ^ 2 : Matrix _ _ ℂ) i i = secondIndicator P i.rep ^ 2 := by
  have nz : δ ≠ 0 := fun h => ribbonGlobalDimension_ne_zero_over ℂ r hm
    (by rw [← hδ, h, zero_pow (by decide : 2 ≠ 0)])
  let : Simple (i.repᘁ : C) := simple_rightDual ℂ i.rep
  have e : i = fusionDualClass ℂ i ↔ Nonempty (i.rep ≅ i.repᘁ) := by
    rw [← SimpleClass.of_eq_iff, i.of_rep]
    rfl
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, sq S,
    sMatrix_square_over ℂ r hm, e]
  split
  · rename_i h
    rw [← hδ, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ nz)]
    exact (sq_eq_one_iff.mpr (secondIndicator_selfDual P _ h.some)).symm
  · rename_i h
    rw [secondIndicator_of_not_selfDual P _ h, mul_zero, sq, zero_mul]

/-- The trace of the torus involution is the sum of squares of the genuine
second indicators of the simple objects. -/
theorem torus_involution_trace {δ : ℂ} (hδ : δ ^ 2 = D) :
    Matrix.trace ((δ⁻¹ • S) ^ 2) =
      ∑ i : SimpleClass C, secondIndicator P i.rep ^ 2 :=
  Finset.sum_congr rfl fun i _ => torus_involution_entry r hm hδ i

end Involution

section Surgery
open ModularFunctor
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
  (r : RibbonStructure C) (hm : r.IsModular k)
  (δ : kˣ) (hδ : (δ : k) ^ 2 = ∑ i, ribbonSimpleDimensionOver k r i ^ 2)

include hm hδ

/-- The normalized positive Gauss sum is a unit. -/
def surgeryAnomaly : kˣ :=
  Units.mk0 (positiveGaussSum k r / (δ : k)) (div_ne_zero
    (left_ne_zero_of_mul (show positiveGaussSum k r * negativeGaussSum k r ≠ 0 by
      rw [positive_mul_negativeGaussSum k r hm]
      exact ribbonGlobalDimension_ne_zero_over k r hm)) δ.ne_zero)

/-- The first Kirby move on the surgery scalar. The correction exponent
is minus the signature. Adjoining a split `+1` or `-1` framed unknot
multiplies the unnormalized value by the corresponding categorical Gauss sum. -/
theorem surgeryScalar_blowup (n : ℕ) (σ : ℤ) (value : k) :
    let a := surgeryAnomaly k r hm δ
    surgeryScalar δ a (n+1) (σ-1) (value * positiveGaussSum k r) =
      surgeryScalar δ a n σ value ∧
    surgeryScalar δ a (n+1) (σ+1) (value * negativeGaussSum k r) =
      surgeryScalar δ a n σ value := by
  intro a
  have hp : positiveGaussSum k r = (a : k) * δ :=
    (div_mul_cancel₀ (positiveGaussSum k r) δ.ne_zero).symm
  have hn : negativeGaussSum k r * (a : k) = δ := by
    change negativeGaussSum k r * (positiveGaussSum k r / (δ : k)) = _
    rw [← mul_div_assoc, mul_comm, positive_mul_negativeGaussSum k r hm, ← hδ, sq,
      mul_div_cancel_right₀ _ δ.ne_zero]
  have ex : -((n+1 : ℕ) : ℤ) - 1 = (-(n : ℤ) - 1) - 1 := by omega
  simp only [surgeryScalar, ex, zpow_sub, zpow_one, zpow_add, Units.val_mul,
    Units.val_inv_eq_inv_val]
  constructor
  · rw [hp]
    field_simp
  · rw [show negativeGaussSum k r = (δ : k) / (a : k) from (eq_div_iff a.ne_zero).mpr hn]
    field_simp

end Surgery
end CatLib.FusionCenter
