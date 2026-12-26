/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:27:31 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SimpleLifts

/-! # Dimensions and uniqueness of the lift of a self-dual simple -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter

open CatLib
set_option backward.isDefEq.respectTransparency false

section Fusion

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

/-- The component constructed from a self-duality has equal left and right
quantum dimensions, independently of a pivotal structure. -/
theorem selfDualLift_dimension {X : C} (e : X ≅ Xᘁ) :
    quantumDimension ℂ (selfDualLift e).hom = quantumDimension ℂ (X := (Xᘁ : C)) (rightAdjointMate (selfDualLift e).inv) :=
  quantumDimension_conjugate ℂ e _ _ (selfDualLift_dual e)

/-- The actual squared norm of a self-dual simple is the square of its
self-dual quantum dimension. -/
theorem squaredNorm_selfDualLift {X : C} (e : X ≅ Xᘁ) :
    squaredNormOfIso ℂ (selfDualLift e) = (quantumDimension ℂ (selfDualLift e).hom) ^ 2 := by
  rw [squaredNormOfIso_eq]
  change _ * quantumDimension ℂ (X := (Xᘁ : C)) (rightAdjointMate (selfDualLift e).inv) = _
  rw [← selfDualLift_dimension e, pow_two]
  rfl

/-- Rescaling a self-duality on a complex simple object preserves its
inverse-transpose component. -/
theorem selfDualLift_unique {X : C} [Simple X] (e f : X ≅ Xᘁ) :
    selfDualLift e = selfDualLift f := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (f.hom ≫ e.inv)
  have hf : f.hom = c • e.hom := by simpa [Linear.smul_comp] using (hc =≫ e.hom).symm
  have hm : f.homᘁ = c • e.homᘁ := by rw [hf]; simp [rightAdjointMate]
  apply Iso.ext
  apply (cancel_mono (dualIso f).hom).mp
  change (e.hom ≫ e.invᘁ) ≫ f.homᘁ = (f.hom ≫ f.invᘁ) ≫ f.homᘁ
  have hfId : f.invᘁ ≫ f.homᘁ = 𝟙 _ := (dualIso f).inv_hom_id
  have heId : e.invᘁ ≫ e.homᘁ = 𝟙 _ := (dualIso e).inv_hom_id
  rw [Category.assoc, Category.assoc, hfId, Category.comp_id, hm, Linear.comp_smul,
    heId, Linear.comp_smul, Category.comp_id, hf]

end Fusion

end CatLib.FusionCenter
