/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:35:25 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.RankArithmetic
public import CatLib.NumberTheory.RankNorm

/-! # A norm bound for FP dimension in the modular case

For any number field `K` containing the simple ribbon dimensions, every
conjugate of every formal codegree is at least one. The Perron codegree
therefore gives `FPdim(C) ≤ |Norm(K/ℚ)(dim(C))|`. In particular, if `B`
clears the denominator of `1 / dim(C)`, the multiplicities are bounded
by `B^[K:ℚ]`, even for non-pseudo-unitary categories.

This complements the unit equation of Bruillard, Ng, Rowell and Wang,
*Rank-finiteness for modular categories*, §3.2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ j : L, ‖d j‖ ^ 2

/-- The conjugates of `D / dᵢ²` all have absolute value at least one.
The proof only uses the total reality of the spherical dimensions. -/
theorem one_le_norm_conjugate_dimension_ratio (i : L) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    1 ≤ ‖σ (((D : ℝ) : ℂ) / d i ^ 2)‖ := by
  have sqnorm (j : L) : σ (d j) ^ 2 = ((‖σ (d j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
      simpleDimension_pivotal,sphericalDimension_galois_real _ r.isSpherical σ,sq]
  have nonneg (j : L) : 0 ≤ ‖σ (d j)‖ ^ 2 := sq_nonneg _
  have pos : 0 < ‖σ (d i)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr ((map_ne_zero σ).mpr (ribbonSimpleDimension_ne_zero r i))) _
  simp only [Complex.ofReal_sum,ribbonDimension_norm_sq,map_div₀,map_sum,map_pow,sqnorm]
  rw [← Complex.ofReal_sum,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => nonneg j),Real.norm_of_nonneg pos.le]
  exact (one_le_div pos).mpr (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i))

variable (hm : r.IsModular ℂ) {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]

include hm in
/-- The absolute field norm of the spherical global dimension bounds the
Frobenius–Perron dimension in any number field containing the simple dimensions. -/
theorem modular_globalFPDim_le_abs_norm (field : ∀ i, d i ∈ K) (a : K)
    (eq : (a : ℂ) = ((D : ℝ) : ℂ)) :
    fusionGlobalFPDim (C := C) ℂ ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ a)‖ := by
  obtain ⟨i,hi⟩ := exists_modularWeight_inv_eq_globalFPDim r hm
  let b : K := ⟨d i ^ 2,K.pow_mem (field i) 2⟩
  have nb : b ≠ 0 := fun e => pow_ne_zero 2 (ribbonSimpleDimension_ne_zero r i) (congrArg K.val e)
  have ib : IsIntegral ℤ b := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    change IsIntegral ℤ (d i ^ 2)
    exact (pivotalDimension_isIntegral ℂ _ _).pow 2
  have id : (a : ℂ) / (b : ℂ) = (((modularWeight r i)⁻¹ : ℝ) : ℂ) := by
    rw [eq,modularWeight,inv_div,Complex.ofReal_div,ribbonDimension_norm_sq]
    rfl
  rw [← hi,← Real.norm_of_nonneg (inv_pos.mpr (modularWeight_pos r i)).le,
    ← Complex.norm_real,← id]
  apply div_le_abs_fieldNorm nb ib
  intro σ
  rw [eq]
  exact one_le_norm_conjugate_dimension_ratio r i σ

include hm in
/-- If `B / dim(C)` is integral and `B ≠ 0`, then `FPdim(C) ≤ B^[K:ℚ]`. -/
theorem modular_globalFPDim_le_of_denominator (field : ∀ i, d i ∈ K)
    {B : ℕ} (pos : 0 < B) (integral : IsIntegral ℤ ((B : ℂ) / ((D : ℝ) : ℂ))) :
    fusionGlobalFPDim (C := C) ℂ ≤ (B : ℝ) ^ Module.finrank ℚ K := by
  have mem : ((D : ℝ) : ℂ) ∈ K := by
    simp only [Complex.ofReal_sum,ribbonDimension_norm_sq]
    exact K.sum_mem fun j _ => K.pow_mem (field j) 2
  let a : K := ⟨_,mem⟩
  have ne : a ≠ 0 := by
    intro h
    have hz : ((D : ℝ) : ℂ) = 0 := congrArg K.val h
    simp only [Complex.ofReal_sum,ribbonDimension_norm_sq] at hz
    exact sphericalGlobalDimension_ne_zero _ r.isSpherical hz
  have i : IsIntegral ℤ ((B : K) / a) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    rw [map_div₀,map_natCast]
    exact integral
  have nb : (B : K) ≠ 0 := by exact_mod_cast pos.ne'
  apply (modular_globalFPDim_le_abs_norm r hm field a rfl).trans
  apply (abs_fieldNorm_le_of_integral_div ne nb i).trans_eq
  rw [← map_natCast (algebraMap ℚ K),Algebra.norm_algebraMap,map_pow,map_natCast,
    norm_pow,Complex.norm_natCast]

include hm in
/-- For a fixed denominator `B` of `dim(C)⁻¹`, the full rank-`n` table lies
in an explicit finite box. The exponent is `φ(rankConductor n)`. -/
theorem modular_table_mem_of_denominator {n B : ℕ} (e : Fin n ≃ L)
    (pos : 0 < B) (integral : IsIntegral ℤ ((B : ℂ) / ((D : ℝ) : ℂ))) :
    categoryTable ℂ e ∈ boundedFusionTables n (B ^ (rankConductor n).totient) := by
  have h := modular_globalFPDim_le_of_denominator r hm (modular_rank_arithmetic r hm e).1
    pos integral
  rw [rankField,indicatorValueField_degree (rankConductor_pos n)] at h
  apply categoryTable_mem_bounded ℂ e
  rwa [Nat.cast_pow]

end CatLib
