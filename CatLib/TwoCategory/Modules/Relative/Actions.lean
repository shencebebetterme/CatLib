/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:31:18 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Crossing
public import CatLib.TensorCategory.Module.BimoduleCategory
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-! # Bimodules from commuting endofunctors -/

@[expose] public section
noncomputable section
namespace CatLib.CommutingTranslations
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxMonoidal RelativeHalfBraiding
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C E P : Type*} [Category* C] [Category* E] [Category* P]
  [MonoidalCategory C] [MonoidalCategory E]

/-- Evaluate a reversed monoidal family of endofunctors on the left. -/
@[instance_reducible] def leftAction (L : Cᴹᵒᵖ ⥤ P ⥤ P) [L.Monoidal] :
    MonoidalLeftAction C P := by
  letI := actionOfMonoidalFunctorToEndofunctor L
  exact MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C P

/-- Evaluate a monoidal family of endofunctors on the right. -/
@[instance_reducible] def rightAction (R : E ⥤ P ⥤ P) [R.Monoidal] :
    MonoidalRightAction E P :=
  actionOfMonoidalFunctorToEndofunctor R

variable {L : Cᴹᵒᵖ ⥤ P ⥤ P} {R : E ⥤ P ⥤ P} [L.Monoidal] [R.Monoidal]
  (t : CommutingTranslations L R)

/-- Each right translation commutes with the left action. -/
@[instance_reducible] def translation (Y : E) :
    letI := leftAction L
    (R.obj Y).LeftLinear C := by
  letI := leftAction L
  letI : (R.obj Y).LaxLeftLinear C := {
    μₗ X p := (t.swap (mop X) Y).hom.app p
    μₗ_naturality_left := fun f p => NatTrans.congr_app (t.natL f.mop Y) p
    μₗ_naturality_right := fun X _ _ g => (t.swap (mop X) Y).hom.naturality g
    μₗ_associativity := by
      intro X X' p
      apply (cancel_epi (αₗ X X' ((R.obj Y).obj p)).inv).mp
      apply (cancel_mono ((R.obj Y).map (αₗ X X' p).inv)).mp
      rw [Iso.inv_hom_id_assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
        Iso.hom_inv_id, (R.obj Y).map_id, Category.comp_id, Category.assoc]
      have h := NatTrans.congr_app (t.tensorL (mop X') (mop X) Y) p
      change _ ≫ _ = (𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _) ≫ _ at h
      simpa only [Category.id_comp, Category.comp_id, Category.assoc] using! h
    μₗ_unitality := by
      intro p
      apply (cancel_epi (λₗ[C] ((R.obj Y).obj p)).inv).mp
      apply (cancel_mono ((R.obj Y).map (λₗ[C] p).inv)).mp
      rw [Iso.inv_hom_id, Category.id_comp, Category.assoc, Category.assoc, ← Functor.map_comp,
        Iso.hom_inv_id, (R.obj Y).map_id, Category.comp_id]
      have h := NatTrans.congr_app (t.unitL Y) p
      change _ ≫ _ = 𝟙 _ ≫ 𝟙 _ ≫ _ at h
      simpa only [Category.id_comp] using! h.symm }
  letI (X : C) (p : P) : IsIso (μₗ (R.obj Y) X p) :=
    inferInstanceAs (IsIso ((t.swap (mop X) Y).hom.app p))
  exact ModuleInternalHom.leftLinearOfIsIso _

/-- The two evaluation actions form a bimodule, with the specified crossing as interchange. -/
@[instance_reducible] def bimodule :
    letI := leftAction L
    letI := rightAction R
    BimoduleCategory C E P := by
  letI := leftAction L
  letI := rightAction R
  exact {
    translation Y := t.translation Y
    naturality g := fun X p => (NatTrans.congr_app (t.natR (mop X) g) p).symm
    tensor X p Y Y' := by
      have h := NatTrans.congr_app (t.tensorR (mop X) Y Y') p
      change _ ≫ _ = (𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _) ≫ _ at h
      simpa only [Category.id_comp, Category.comp_id, Category.assoc] using! h.symm
    unit X p := by
      apply (cancel_epi (X ⊴ₗ (ρᵣ[E] p).inv)).mp
      apply (cancel_mono (ρᵣ[E] (X ⊙ₗ p)).inv).mp
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.assoc,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have h := NatTrans.congr_app (t.unitR (mop X)) p
      change _ ≫ _ = 𝟙 _ ≫ 𝟙 _ ≫ _ at h
      simpa only [Category.id_comp] using! h }

end CatLib.CommutingTranslations
