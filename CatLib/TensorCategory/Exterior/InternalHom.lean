/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:50:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomDuality
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Internal Homs and tensoring a map of orbits

Faitg, Gainutdinov and Schweigert, Lemma 3.9. Only a right
dual in the acting category is needed for the target variable.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C N : Type*} [Category* C] [Category* N] [MonoidalCategory C]
  [MonoidalLeftAction C N]
namespace ModuleInternalHom
variable [RightRigidCategory C] {m n : N} {H X Y X' Y' Z Z' : C}
  (h : ModuleInternalHom C m n H)

/-- FGS Lemma 3.9(1). -/
def orbitEquiv (X Y : C) : (X ⊙ₗ m ⟶ Y ⊙ₗ n) ≃ (X ⟶ Y ⊗ H) :=
  (h.actTarget Y Yᘁ).homEquiv.symm

theorem orbitEquiv_symm (f : X ⟶ Y ⊗ H) :
    (h.orbitEquiv X Y).symm f = f ⊵ₗ m ≫ (αₗ Y H m).hom ≫ Y ⊴ₗ h.eval := by
  rw [← h.actTarget_eval Y Yᘁ]
  exact (h.actTarget Y Yᘁ).homEquiv_eq _

theorem orbitEquiv_left (g : X' ⟶ X) (f : X ⊙ₗ m ⟶ Y ⊙ₗ n) :
    h.orbitEquiv X' Y (g ⊵ₗ m ≫ f) = g ≫ h.orbitEquiv X Y f := by
  obtain ⟨f, rfl⟩ := (h.orbitEquiv X Y).symm.surjective f
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply, orbitEquiv_symm, orbitEquiv_symm,
    comp_actionHomLeft, assoc]

theorem orbitEquiv_right (g : Y ⟶ Y') (f : X ⊙ₗ m ⟶ Y ⊙ₗ n) :
    h.orbitEquiv X Y' (f ≫ g ⊵ₗ n) = h.orbitEquiv X Y f ≫ g ▷ H := by
  obtain ⟨f, rfl⟩ := (h.orbitEquiv X Y).symm.surjective f
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply, orbitEquiv_symm, orbitEquiv_symm]
  simp [whiskerRight_actionHomLeft, -actionHomLeft_action, action_exchange]

/-- FGS Lemma 3.9(2), including the action and tensor associators. -/
theorem orbitEquiv_tensor (g : Z ⟶ Z') (f : X ⊙ₗ m ⟶ Y ⊙ₗ n) :
    h.orbitEquiv (Z ⊗ X) (Z' ⊗ Y)
      ((αₗ Z X m).hom ≫ (g ⊙ₗₘ f) ≫ (αₗ Z' Y n).inv) =
        (g ⊗ₘ h.orbitEquiv X Y f) ≫ (α_ Z' Y H).inv := by
  obtain ⟨f, rfl⟩ := (h.orbitEquiv X Y).symm.surjective f
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply, orbitEquiv_symm, orbitEquiv_symm]
  simp [actionHom_def, tensorHom_def, whiskerRight_actionHomLeft, -actionHomLeft_action]
  rw [← associator_actionHom_assoc, inv_hom_actionHomLeft_assoc, Iso.inv_hom_id_assoc]

end ModuleInternalHom

end CatLib
