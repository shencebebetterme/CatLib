/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:27:37 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.DrinfeldComparison
public import CatLib.TensorCategory.Distinguished.BraidedRadfordDrinfeld

/-! # The Casimir without a pivotal structure -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- The ordinary Drinfeld map followed by the inverse reverse Drinfeld map. -/
def casimir : 𝟭 C ≅ 𝟭 C :=
  drinfeldNatIso C ≪≫ (@drinfeldNatIso C _ _ (reverseBraiding C) _).symm

variable {C}

theorem casimir_hom (X : C) :
    (casimir C).hom.app X = (drinfeldIso X).hom ≫
      (@drinfeldIso C _ _ (reverseBraiding C) X _ _).inv := rfl

/-- The inverse reverse map is the right mate of the Drinfeld
comparison on the left dual, using the given evaluation with X. -/
theorem casimir_mate (X : C) :
    (casimir C).hom.app X = (drinfeldIso X).hom ≫
      @rightAdjointMate C _ _ (ᘁX : C) (Xᘁ : C) ⟨X⟩ ⟨((Xᘁ : C)ᘁ : C)⟩
        (Radford.drinfeld (ᘁX : C) X (Xᘁ : C)).hom := by
  rw [casimir_hom,← Radford.reverseDrinfeld_inv_eq_mate (ᘁX : C) X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)]
  rfl

/-- Equation (1) in Etingof, *On Vafa's theorem for tensor categories*. -/
theorem casimir_tensor (X Y : C) :
    (doubleBraiding X Y).hom ≫ (casimir C).hom.app (X ⊗ Y) ≫ (doubleBraiding X Y).hom =
      (casimir C).hom.app X ⊗ₘ (casimir C).hom.app Y := by
  rw [casimir_hom,casimir_hom,casimir_hom,← Category.assoc,← Category.assoc,
    drinfeldIso_tensor,Category.assoc (_ ⊗ₘ _),
    @drinfeldIso_inv_tensor C _ _ (reverseBraiding C) _ X Y]
  change (_ ≫ _ ≫ (doubleBraiding X Y).inv) ≫ (doubleBraiding X Y).hom = _
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,tensorHom_comp_tensorHom]

end CatLib
