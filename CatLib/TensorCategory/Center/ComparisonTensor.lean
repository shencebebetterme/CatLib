/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:29:21 +08:00
-/
module

public import CatLib.TensorCategory.Center.ComparisonMonodromy
public import CatLib.TensorCategory.Center.PositiveActionOnClasses

/-! # The tensor equation for comparison of central actions -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {M : Type*} [Category* M] [MonoidalLeftAction C M]
    {Z W Y T : Center C} {m n : M}
local notation "N" => reverseBraided (A := C)
local notation "P" => Center.ofBraided C

theorem linear_iff (Z Y : Center C) (X : C)
    (f : Z.1 ⊙ₗ m ⟶ Y.1 ⊙ₗ m) (a : Z.1 ⊙ₗ X ⊙ₗ m ⟶ Y.1 ⊙ₗ X ⊙ₗ m) :
    (centralActionIso Z X m).inv ≫ a =
      X ⊴ₗ f ≫ (centralActionIso ((P).obj Y.1) X m).inv ↔
    (αₗ Z.1 X m).hom ≫ a = through ((N).obj X) Z Y f ≫ (αₗ Y.1 X m).hom := by
  rw [Iso.inv_comp_eq,← cancel_epi (αₗ Z.1 X m).hom]
  simp only [centralActionIso,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,
    Category.assoc,Iso.hom_inv_id_assoc,through,leftActionMap]
  rfl

theorem tensor_step (Z W Y T : Center C)
    (f : Z.1 ⊙ₗ m ⟶ Y.1 ⊙ₗ m) (g : W.1 ⊙ₗ m ⟶ T.1 ⊙ₗ m)
    (a : Z.1 ⊙ₗ T.1 ⊙ₗ m ⟶ Y.1 ⊙ₗ T.1 ⊙ₗ m)
    (l : (αₗ Z.1 T.1 m).hom ≫ a = through ((N).obj T.1) Z Y f ≫ (αₗ Y.1 T.1 m).hom) :
    Z.1 ⊴ₗ g ≫ a ≫ (αₗ Y.1 T.1 m).inv ≫ (β_ Y.1 T.1).hom ⊵ₗ m ≫ (β_ Y T).inv.f ⊵ₗ m =
      (αₗ Z.1 W.1 m).inv ≫ combine Z W Y T f g := by
  have h := (Iso.inv_comp_eq (αₗ Z.1 T.1 m)).mpr l.symm
  rw [← h]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,combine,leftActionMap,Iso.inv_hom_id_assoc]
  change _ ≫ _ ≫ ((β_ Z T).hom.f ⊵ₗ m ≫ leftActionMap T.1 Z Y f ≫
    (β_ Y.1 T.1).inv ⊵ₗ m) ≫ _ = _
  simp only [Category.assoc,← comp_actionHomLeft_assoc (β_ Y.1 T.1).inv,Iso.inv_hom_id,
    id_actionHomLeft,Category.id_comp,leftActionMap]

end CatLib.SectionTransport
