/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:52:56 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DimensionFields
public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import CatLib.NumberTheory.FixedIntegers
public import CatLib.FusionRing.Grading.ReturnPeriod

/-! # Squared dimensions of tensor generators

If the square of the generator's Perron dimension is rational,
every simple has rational squared dimension. Indeed, its tensor
square is supported in an even power of the generator.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] {X : C}

theorem IsTensorGenerator.global_mem_of_square (gen : IsTensorGenerator X)
    (K : IntermediateField ℚ ℂ) (sq : (fusionFPDim k X : ℂ)^2 ∈ K) :
    (fusionGlobalFPDim (C := C) k : ℂ) ∈ K := by
  let B := fusionBasedRingData (C := C) k
  let x := fusionObjectClass k X
  have hu : B.IsUnital := (fusionBasedRingData_isFusion k).2
  have hx : ∀ i, 0 ≤ B.basis.repr x i := fusionObjectClass_nonneg k X
  let f := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  rw [fusionFPDim_eq_basedRing] at sq
  change (f x : ℂ)^2 ∈ K at sq
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C)),Complex.ofReal_sum]
  apply K.sum_mem
  intro i _
  obtain ⟨n,hn⟩ := (isTensorGenerator_iff_powerGenerates k X).mp gen i
  have inside : (B.fpDim (x ^ (n*2)) : ℂ) ∈ K := by
    change (f (x ^ (n*2)) : ℂ) ∈ K
    rw [map_pow,Complex.ofReal_pow,mul_comm n,pow_mul]
    exact K.pow_mem sq n
  simp only [Equiv.refl_apply,fusionFPDim_eq_basedRing,fusionObjectClass_rep,Complex.ofReal_pow]
  change (f (B.basis i) : ℂ)^2 ∈ K
  rw [← Complex.ofReal_pow,← map_pow]
  apply B.fpDim_mem_of_support K
  intro j hj
  exact (B.fpDim_mem_iff_support hu K (B.pow_coords_nonneg hx _)).mp inside j
    (B.power_support_of_power hx hn 2 hj)

theorem IsTensorGenerator.weaklyIntegral_of_fixed_square (gen : IsTensorGenerator X)
    (fixed : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ ((fusionFPDim k X : ℂ)^2) = (fusionFPDim k X : ℂ)^2) :
    IsWeaklyIntegralFusion (C := C) k := by
  obtain ⟨z,hz⟩ := integer_of_fixed_complex
    (((isIntegral_algebraMap_iff (R := ℤ) (A := ℝ) (B := ℂ)).mpr (fusionFPDim_isIntegral k X)).pow 2) fixed
  change (z : ℂ) = (fusionFPDim k X : ℂ)^2 at hz
  have mem := gen.global_mem_of_square k ⊥ (by rw [← hz]; exact IntermediateField.intCast_mem _ _)
  obtain ⟨q,hq⟩ := mem_bot.mp mem
  exact (rational_globalFPDim_iff_over k).mp ⟨q,Complex.ofReal_injective
    (by rw [Complex.ofReal_ratCast]; exact hq.symm)⟩

end CatLib
