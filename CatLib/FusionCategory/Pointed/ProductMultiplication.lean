/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:04:10 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.GroupRingAssociator

/-! # The associator in multiplication coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.Categorification
open CategoryTheory MonoidalCategory
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k] {C : Type*} [Category.{u} C]
    [FusionCategory k C] (R : Categorification (groupRingBased G) k C)
set_option backward.isDefEq.respectTransparency false

local notation "X" => productRep R

theorem productScalar_inv (a b c : G) :
    (α_ ((X) a) ((X) b) ((X) c)).hom ≫ (X) a ◁ (R.productBasis b c rfl).inv ≫
        (R.productBasis a (b*c) (mul_assoc a b c).symm).inv =
      (R.productScalar a b c : k) •
        ((R.productBasis a b rfl).inv ▷ (X) c ≫ (R.productBasis (a*b) c rfl).inv) := by
  let l := R.productBasis (a*b) c rfl ≪≫ whiskerRightIso (R.productBasis a b rfl) ((X) c)
  let r := R.rightTree a b c
  have e : l.hom ≫ (α_ ((X) a) ((X) b) ((X) c)).hom = (R.productScalar a b c : k) • r.hom := by
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc]
    exact R.productScalar_spec a b c
  change _ ≫ r.inv = _ • l.inv
  apply (cancel_epi l.hom).mp
  rw [← Category.assoc,e,Linear.smul_comp,Linear.comp_smul,Iso.hom_inv_id,Iso.hom_inv_id]

end CatLib.Categorification
