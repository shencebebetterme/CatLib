/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:14:33 +08:00
-/
module

public import CatLib.Modular.HandleFormula
public import CatLib.Modular.HigherGaussSum
public import CatLib.Modular.IntegerGaussSumOver
public import CatLib.FusionCategory.Center.ProjectiveGalois
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Galois action on the higher Gauss sums

Ng, Schopieray and Wang, *Higher Gauss sums of modular categories*,
Theorem 4.1, equation (4.10). The normalized dimensions are recovered
from the values of the handles, so the permutation here is exactly the
character permutation which controls the twist ratios.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory
open scoped Classical
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r
local notation "u" => fusionUnitClass (C := C) ℂ

/-- The higher Gauss sum with signed exponent. -/
def integerGaussSum (n : ℤ) : ℂ := ∑ i : L, d i ^ 2 * t i ^ n

theorem integerGaussSum_eq_over (n : ℤ) :
    integerGaussSum r n = integerGaussSumOver ℂ r n := rfl

@[simp] theorem integerGaussSum_natCast (n : ℕ) :
    integerGaussSum r n = higherGaussSum r n := by
  simp only [integerGaussSum,higherGaussSum,zpow_natCast]

@[simp] theorem integerGaussSum_one : integerGaussSum r 1 = ribbonGaussSum r := by
  simpa using integerGaussSum_natCast r 1

include hm

/-- Evaluating the handle shows that `dᵢ² / dim(C)` is permuted by Galois. -/
theorem galois_normalized_weight (σ : ℂ ≃+* ℂ) (π : Equiv.Perm L)
    (hπ : ∀ i x, σ (S i x / d i) = S (π i) x / d (π i)) (i : L) :
    σ (d i ^ 2 / D) = d (π i) ^ 2 / D := by
  have h (a : L) : ∑ x : L, (S a x / d a) * (S a (fusionDualClass ℂ x) / d a) =
      D / d a ^ 2 := hopf_handle_value ℂ r hm a
  rw [← inv_div, map_inv₀, ← h, map_sum]
  simp_rw [map_mul, hπ]
  rw [h, inv_div]

/-- If `σ` acts by the inverse of `n` on the twists, then
`τ_(an) = σ(τ_a) dim(C) / σ(dim(C)) θ_(π(1))^(an)`. -/
theorem integerGaussSum_galois (σ : ℂ ≃+* ℂ) (n : ℤ)
    (inv : ∀ i : L, σ (t i) ^ n = t i) :
    ∃ π : Equiv.Perm L, (∀ i x, σ (S i x / d i) = S (π i) x / d (π i)) ∧
      ∀ a : ℤ, integerGaussSum r (a*n) =
        σ (integerGaussSum r a) * (D / σ D) * t (π u) ^ (a*n) := by
  obtain ⟨π,move,ratios⟩ := ribbon_galois_twist_ratios r hm σ
  have nz : D ≠ 0 := ribbonGlobalDimension_ne_zero_over ℂ r hm
  have snz := (map_ne_zero σ).mpr nz
  have dim (i : L) : d (π i) ^ 2 = σ (d i ^ 2) * (D / σ D) := by
    have e := galois_normalized_weight r hm σ π move i
    rw [map_div₀, div_eq_div_iff snz nz] at e
    rw [← mul_div_assoc, eq_div_iff snz]
    exact e.symm
  have twist (i : L) : t (π i) ^ n = σ (t i) * t (π u) ^ n := by
    have h := congrArg (· ^ n) (ratios i u)
    rw [twistScalar_vacuum_over, div_one, div_zpow, ← map_zpow₀, inv] at h
    exact ((eq_div_iff (zpow_ne_zero _ (Vafa.twistUnit ℂ r (π u)).ne_zero)).mp h).symm
  refine ⟨π,move,fun a => ?_⟩
  unfold integerGaussSum
  rw [← Equiv.sum_comp π, map_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [dim, mul_comm a n, zpow_mul, twist, mul_zpow, zpow_mul, map_mul]
  simp only [map_pow,map_zpow₀]
  ring

/-- If `σ` acts by the inverse of `n` on the twists, then
`τ_(an) = σ(τ_a) dim(C) / σ(dim(C)) θ_(π(1))^(an)`. -/
theorem higherGaussSum_galois (σ : ℂ ≃+* ℂ) (n : ℕ)
    (inv : ∀ i : L, σ (t i) ^ n = t i) :
    ∃ π : Equiv.Perm L, (∀ i x, σ (S i x / d i) = S (π i) x / d (π i)) ∧
      ∀ a : ℕ, higherGaussSum r (a*n) =
        σ (higherGaussSum r a) * (D / σ D) * t (π u) ^ (a*n) := by
  obtain ⟨π,move,h⟩ := integerGaussSum_galois r hm σ n (by simpa using inv)
  refine ⟨π,move,fun a => ?_⟩
  simpa only [← Int.natCast_mul,integerGaussSum_natCast,zpow_natCast] using h a

/-- Theorem 4.1, nonvanishing. For every index coprime to the common
twist period, the higher central charge is defined. -/
theorem higherGaussSum_ne_zero_of_coprime (n : ℕ) (cop : n.Coprime (ribbonTwistLevel r)) :
    higherGaussSum r n ≠ 0 := by
  obtain ⟨τ,hτ⟩ := CyclotomicProjection.power_automorphism (ribbonTwistLevel_pos r) cop.symm
  let σ := τ.symm.toRingEquiv
  have inv (i : L) : σ (t i) ^ n = t i := by
    have period := (ribbonTwistLevel_dvd_iff r _).mp (dvd_refl _) i
    rw [← hτ _ (by rw [← map_pow, period, map_one])]
    exact τ.apply_symm_apply _
  obtain ⟨π,_,eq⟩ := higherGaussSum_galois r hm σ n inv
  have nz : D ≠ 0 := ribbonGlobalDimension_ne_zero_over ℂ r hm
  have first : higherGaussSum r 1 ≠ 0 := by
    rw [higherGaussSum_one]
    exact left_ne_zero_of_mul (show positiveGaussSum ℂ r * negativeGaussSum ℂ r ≠ 0 by
      rw [positive_mul_negativeGaussSum ℂ r hm]
      exact nz)
  have h := eq 1
  rw [one_mul] at h
  rw [h]
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero σ).mpr first)
    (div_ne_zero nz ((map_ne_zero σ).mpr nz))) (pow_ne_zero _ (Vafa.twistUnit ℂ r _).ne_zero)

end CatLib.FusionCenter
