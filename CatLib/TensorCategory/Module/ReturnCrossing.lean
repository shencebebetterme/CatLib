/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:37:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralReturns

/-! # Restriction of a central return to a homogeneous component -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [Category* M] [MonoidalCategory C] [MonoidalLeftAction C M]

/-- Restrict a central return to any pair of morphisms related by a crossing. -/
theorem CentralReturn.crossing {Z : Center C} {m : M} {t : Z.1 ⊙ₗ m ⟶ m}
    (ht : CentralReturn Z m t) {X Y : C} (f g : X ⟶ Z.1) (c : X ⊗ Y ⟶ Y ⊗ X)
    (e : f ▷ Y ≫ (Z.2.β Y).hom = c ≫ Y ◁ g) (h : Y ⊙ₗ m ⟶ m) :
    ((αₗ X Y m).inv ≫ c ⊵ₗ m ≫ (αₗ Y X m).hom) ≫ Y ⊴ₗ (g ⊵ₗ m ≫ t) ≫ h =
      X ⊴ₗ h ≫ f ⊵ₗ m ≫ t := by
  have a := actionAssocIso_inv_naturality f (𝟙 Y) (𝟙 m)
  have d := actionAssocIso_hom_naturality (𝟙 Y) g (𝟙 m)
  simp only [tensorHom_id,id_tensorHom,actionHom_id,id_actionHom,id_actionHomLeft] at a d
  have u := congrArg (fun q => f ⊵ₗ (Y ⊙ₗ m) ≫ q) (ht Y h)
  change f ⊵ₗ (Y ⊙ₗ m) ≫ ((αₗ Z.1 Y m).inv ≫ (Z.2.β Y).hom ⊵ₗ m ≫
    (αₗ Y Z.1 m).hom) ≫ _ = _ at u
  rw [Category.assoc,Category.assoc,reassoc_of% a,← comp_actionHomLeft_assoc,e,
    comp_actionHomLeft_assoc,reassoc_of% d] at u
  simp only [Category.assoc,actionHomRight_comp,action_exchange_assoc]
  exact u

end CatLib
