/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:48:06 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.WeaklyIntegral
public import CatLib.FusionCategory.Sphericalization.CodegreeQuotient

/-! # Ordinary formal codegree divisibility at integral global FP dimension -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C)

/-- Weak integrality forces equality of the signed global dimension and the
Frobenius–Perron global dimension, before choosing a pivotal structure. -/
theorem signedSquaredDimension_eq_of_weaklyIntegral (hw : IsWeaklyIntegralFusion (C := C) ℂ) :
    signedSquaredDimension sd = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  let h := dimensionCharacters sd
  let N (i j k : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep k.rep
  let s := signedCoefficient sd
  have bound i j k : |s i j k| ≤ (N i j k : ℤ) := (signedCoefficient_bounds sd i j k).1
  obtain ⟨z,hz⟩ := hw
  have integer : ∑ i, h.ordinary i ^ 2 = (z : ℝ) := h.global.symm.trans hz
  have sat := SignedDimension.abs_eq_of_integral_quotient N s h.ordinary bound h.positive
    h.ordinary_product h.signed (fusionUnitClass ℂ) h.signed_unit h.signed_product h.signed_integral
    z integer (integer ▸ h.quotient)
  rw [signedSquaredDimension,h.global, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (quantumDimension ℂ (lift sd i.rep).1.hom)^2 = _
  rw [← h.signed_eq, ← Complex.ofReal_pow, ← sat, sq_abs]

include sd in
/-- Each ordinary codegree divides the global FP dimension of a weakly
integral fusion category with self-dual simples. -/
theorem fpDim_div_codegree_isIntegral_of_weaklyIntegral (hw : IsWeaklyIntegralFusion (C := C) ℂ)
    (χ : GrothendieckRing C →+* ℂ) (nz : CharacterProjector.codegree χ ≠ 0) :
    IsIntegral ℤ ((fusionGlobalFPDim (C := C) ℂ : ℂ) / CharacterProjector.codegree χ) := by
  rw [← signedSquaredDimension_eq_of_weaklyIntegral sd hw]
  exact ordinary_codegree_quotient_isIntegral sd χ nz

end CatLib.SelfDualSphericalization
