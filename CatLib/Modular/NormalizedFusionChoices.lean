/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:33:31 +08:00
-/
module

public import CatLib.Modular.NormalizedChoices

/-! # Change of bidual comparison on fusion multiplicity spaces -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedFusionTrace
open CategoryTheory MonoidalCategory CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (ψ φ : 𝟭 C ≅ doubleDual C)

/-- Changing the comparison multiplies the multiplicity-space trace by the
product of the input scalars divided by the output scalar. Its normalization
in (8.70) is therefore independent of the comparison. -/
theorem normalizedFusion_choice (Y Z W : C) [Simple Y] [Simple Z] [Simple W] :
    normalizedFusion k ψ Y Z W = normalizedFusion k φ Y Z W := by
  obtain ⟨a, ha⟩ := exists_scaleIso k (X := Y) (ψ.app Y) (φ.app Y)
  obtain ⟨b, hb⟩ := exists_scaleIso k (X := Z) (ψ.app Z) (φ.app Z)
  obtain ⟨c, hc⟩ := exists_scaleIso k (X := W) (ψ.app W) (φ.app W)
  have dim {T : C} (v : kˣ) (h : φ.app T = scaleIsoByUnit v (ψ.app T)) :
      rightDim k φ T = (v : k) * rightDim k ψ T := by
    change quantumDimensionLinear k T (φ.app T).hom = _
    rw [h, show (scaleIsoByUnit v (ψ.app T)).hom = (v : k) • (ψ.app T).hom from rfl, map_smul]
    rfl
  let α := ψ ≪≫ φ.symm
  have factors : ((φ.app Y).hom ⊗ₘ (φ.app Z).hom) =
      ((a : k) * (b : k)) • ((ψ.app Y).hom ⊗ₘ (ψ.app Z).hom) := by
    rw [ha, hb]
    change (((a : k) • (ψ.app Y).hom) ⊗ₘ ((b : k) • (ψ.app Z).hom)) = _
    rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, ← tensorHom_def]
  have atW : α.hom.app W = ((↑(c⁻¹) : k)) • 𝟙 W := by
    change (ψ.app W).hom ≫ (φ.app W).inv = _
    rw [hc]
    change (ψ.app W).hom ≫ (((↑(c⁻¹) : k)) • (ψ.app W).inv) = _
    rw [Linear.comp_smul, Iso.hom_inv_id]
    rfl
  have defect : (tensorDefect k φ Y Z).hom =
      ((a : k) * (b : k)) • ((tensorDefect k ψ Y Z).hom ≫ α.hom.app (Y ⊗ Z)) := by
    change ((φ.app Y).hom ⊗ₘ (φ.app Z).hom) ≫ _ ≫ _ = _ •
      (((ψ.app Y).hom ⊗ₘ (ψ.app Z).hom) ≫ _ ≫ _) ≫ _
    rw [factors, Linear.smul_comp]
    simp [α, Category.assoc]
  have linear : Linear.rightComp k W (tensorDefect k φ Y Z).hom =
      ((a : k) * (b : k) * (↑(c⁻¹) : k)) • Linear.rightComp k W (tensorDefect k ψ Y Z).hom := by
    ext f
    change f ≫ (tensorDefect k φ Y Z).hom = ((a : k) * (b : k) * (↑(c⁻¹) : k)) • (f ≫ (tensorDefect k ψ Y Z).hom)
    rw [defect, Linear.comp_smul, ← Category.assoc]
    have nat := α.hom.naturality (f ≫ (tensorDefect k ψ Y Z).hom)
    change (f ≫ _) ≫ α.hom.app (Y ⊗ Z) = α.hom.app W ≫ (f ≫ _) at nat
    rw [nat, atW, Linear.smul_comp]
    erw [Category.id_comp, smul_smul]
  unfold normalizedFusion
  rw [linear, map_smul, dim a ha, dim b hb, dim c hc]
  simp only [Units.val_inv_eq_inv_val, smul_eq_mul]
  field_simp [rightDim_ne_zero k ψ Y, rightDim_ne_zero k ψ Z]

end CatLib.BraidedFusionTrace
