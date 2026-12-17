/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:28:41 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.TensorCategory.Classification
public import CatLib.TensorCategory.Pivotal.Basic

/-! # Cubic invariant tensor multiplicities -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The invariant cubic tensor multiplicity is the fusion coefficient of the dual
in the tensor square, including when the simple is not self-dual. -/
theorem finrank_triple_eq_dual_coefficient (p : PivotalStructure C) (X : C) [Simple X] :
    Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (Xᘁ : C) 3) =
      fusionMultiplicity ℂ X X (Xᘁ : C) := by
  let := simple_rightDual ℂ X
  let e : tensorPowerObject (Xᘁ : C) 3 ≅ (Xᘁ : C) ⊗ ((Xᘁ : C) ⊗ (Xᘁ : C)) :=
    Iso.refl _ ⊗ᵢ (Iso.refl _ ⊗ᵢ (ρ_ _))
  let a := tensorLeftHomLinearEquiv ℂ (𝟙_ C) (Xᘁ : C) ((Xᘁ)ᘁ : C) ((Xᘁ : C) ⊗ (Xᘁ : C))
  let b := tensorRightHomLinearEquiv ℂ (((Xᘁ)ᘁ : C) ⊗ 𝟙_ C) X (Xᘁ : C) (Xᘁ : C)
  exact ((Linear.homCongr ℂ (Iso.refl _) e ≪≫ₗ a.symm ≪≫ₗ b.symm ≪≫ₗ
    Linear.homCongr ℂ (((ρ_ _) ≪≫ (p.iso.app X).symm) ⊗ᵢ Iso.refl X) (Iso.refl _)).finrank_eq).trans
    (simple_hom_finrank_swap ℂ (Xᘁ : C) (X ⊗ X)).symm

/-- The cubic invariant tensors of a self-dual simple count its diagonal fusion coefficient. -/
theorem finrank_triple_of_selfDual (i : SimpleClass C) (s : i.rep ≅ (i.repᘁ : C)) :
    Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3)=
      fusionMultiplicity ℂ i.rep i.rep i.rep := by
  let X := i.rep
  let A : tensorPowerObject (Xᘁ : C) 3 ≅ X ⊗ (X ⊗ X) :=
    s.symm ⊗ᵢ (s.symm ⊗ᵢ ((ρ_ (Xᘁ)) ≪≫ s.symm))
  exact ((Linear.homCongr ℂ (Iso.refl (𝟙_ C)) A) ≪≫ₗ
    (tensorLeftHomLinearEquiv ℂ (𝟙_ C) X (Xᘁ) (X ⊗ X)).symm ≪≫ₗ
    Linear.homCongr ℂ ((ρ_ (Xᘁ)) ≪≫ s.symm) (Iso.refl (X ⊗ X))).finrank_eq

end CatLib.FusionCenter
