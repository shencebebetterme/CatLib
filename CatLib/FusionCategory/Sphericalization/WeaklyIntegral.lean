/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:46:56 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.SignedDimensionData
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionRing.Dimension.SignedCharacter

/-! # Spherical descent at integral global Frobenius–Perron dimension -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C)

attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion

include sd in
/-- Every weakly integral complex fusion category with self-dual simples has a
spherical structure. Its canonical signed dimensions attain the ordinary
Frobenius–Perron dimensions up to signs, and those signs give a tensor section. -/
theorem spherical_of_weaklyIntegral (hw : IsWeaklyIntegralFusion (C := C) ℂ) :
    AdmitsSphericalStructure C := by
  let h := dimensionCharacters sd
  let N (i j k : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep k.rep
  let s := signedCoefficient sd
  have bound i j k : |s i j k| ≤ (N i j k : ℤ) := (signedCoefficient_bounds sd i j k).1
  obtain ⟨z,hz⟩ := hw
  have integer : ∑ i, h.ordinary i ^ 2 = (z : ℝ) := h.global.symm.trans hz
  have sat := SignedDimension.abs_eq_of_integral_quotient N s h.ordinary bound h.positive
    h.ordinary_product h.signed (fusionUnitClass ℂ) h.signed_unit h.signed_product h.signed_integral
    z integer (integer ▸ h.quotient)
  obtain ⟨b,hb⟩ := SignedDimension.resign_of_abs_eq N s h.ordinary bound h.positive h.ordinary_product
    h.signed sat h.signed_product
  exact spherical_of_resigned sd b hb

end CatLib.SelfDualSphericalization
