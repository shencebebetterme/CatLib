/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:53:54 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Product
public import CatLib.TensorCategory.Module.FreeBalanced.SplitProduct

/-! # Coherence for a one-sided tensor inverse -/
@[expose] public section
noncomputable section
namespace CatLib.SubcategoryAction
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
    {U V : C} (e : U ⊗ V ≅ 𝟙_ C)

def insert (X : C) : X ≅ U ⊗ (V ⊗ X) :=
  (λ_ _).symm ≪≫ (e.symm ▷ᵢ X) ≪≫ α_ _ _ _

def expand (m : M) : m ≅ U ⊙ₗ (V ⊙ₗ m) :=
  (λₗ[C] m).symm ≪≫ (actionRight C m).mapIso e.symm ≪≫ αₗ _ _ _

theorem expand_natural {m n : M} (f : m ⟶ n) :
    f ≫ (expand e n).hom = (expand e m).hom ≫ U ⊴ₗ (V ⊴ₗ f) := by
  simp [expand]
  rw [← actionUnitIso_inv_naturality_assoc,action_exchange_assoc]
  simp

theorem insert_natural {X Y : C} (f : X ⟶ Y) :
    f ≫ (insert e Y).hom = (insert e X).hom ≫ U ◁ (V ◁ f) :=
  expand_natural (M := C) e f

theorem expand_action (X : C) (m : M) :
    ((insert e X).hom ⊵ₗ m) ≫ (αₗ U (V ⊗ X) m).hom ≫ U ⊴ₗ (αₗ V X m).hom =
      (expand e (X ⊙ₗ m)).hom := by
  simp only [insert,expand,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,
    Functor.mapIso_hom,comp_actionHomLeft,Category.assoc,associator_actionHom]
  simp [whiskerRight_actionHomLeft,-actionHomLeft_action]
  apply (cancel_epi ((λ_ X).hom ⊵ₗ m)).mp
  rw [hom_inv_actionHomLeft_assoc,leftUnitor_actionHom]
  simp

theorem insert_tensor (X Y : C) :
    (insert e (X ⊗ Y)).hom ≫ U ◁ (α_ V X Y).inv ≫ (α_ U (V ⊗ X) Y).inv =
      (insert e X).hom ▷ Y := by
  have t : (insert e X).hom ▷ Y ≫ (α_ U (V ⊗ X) Y).hom ≫ U ◁ (α_ V X Y).hom =
      (insert e (X ⊗ Y)).hom := expand_action (M := C) e X Y
  rw [← t]
  simp

theorem rotate {X Y : C} (f : X ⟶ Y) {m n : M} (g : m ⟶ n) :
    ((V ◁ f) ⊙ₗₘ g) ≫ (αₗ V Y n).hom =
      (αₗ V X m).hom ≫ V ⊴ₗ (f ⊙ₗₘ g) := by
  simpa using actionAssocIso_hom_naturality (𝟙 V) f g

theorem rotate_tensor (V X Y : C) (m : M) :
    (αₗ V (X ⊗ Y) m).hom ≫ V ⊴ₗ (αₗ X Y m).hom =
      ((α_ V X Y).inv ⊵ₗ m) ≫ (αₗ (V ⊗ X) Y m).hom ≫ (αₗ V X (Y ⊙ₗ m)).hom := by
  apply (cancel_epi ((α_ V X Y).hom ⊵ₗ m)).mp
  rw [hom_inv_actionHomLeft_assoc,associator_actionHom]

end CatLib.SubcategoryAction
