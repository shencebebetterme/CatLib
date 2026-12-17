/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:01:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IncomingCap

/-! # Coevaluation at the first two strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

variable {L : C}

omit [BraidedCategory C] in
theorem bend_cup (a : ExactPairing L X) (f : D ⟶ Y) (g : X ⊗ Y ⟶ Z) :
    X ◁ (f ≫ (λ_ Y).inv ≫ a.coevaluation' ▷ Y ≫ (α_ L X Y).hom ≫ L ◁ g) ≫
      consume a.evaluation' Z = X ◁ f ≫ g := by
  let l := @tensorLeftHomEquiv C _ _ Y L X Z a
  rw [whiskerLeft_comp,Category.assoc]
  exact congrArg (X ◁ f ≫ ·) (l.symm_apply_apply g)

local notation "p" => r.toBraidingTwist.toPivotal
local notation "R" => (Xᘁ : C)

theorem rotated_twist (X : C) :
    η_ X (Xᘁ) ≫ (β_ (Xᘁ : C) X).inv =
      rotationCup p X ≫ (Xᘁ : C) ◁ r.θ.hom.app X := by
  have h := rightDualIso_coevaluation (BraidedCategory.exactPairing_swap X (Xᘁ : C))
    (RightRigidCategory.rightDual (Xᘁ : C)).exact
  change (η_ X (Xᘁ) ≫ (β_ (Xᘁ : C) X).inv) ≫ (Xᘁ : C) ◁ (drinfeldIso X).hom =
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) at h
  change _ = (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫
    (Xᘁ : C) ◁ ((drinfeldIso X).inv ≫ r.θ.inv.app X)) ≫ _
  erw [← h,Category.assoc,← whiskerLeft_comp,Category.assoc (drinfeldIso X).inv,
    Iso.inv_hom_id_app,Category.comp_id,Category.assoc,← whiskerLeft_comp,
    Iso.hom_inv_id,whiskerLeft_id,Category.comp_id]

theorem cup_pass (f : D ⟶ (𝟙_ C ⊗ Y) ⊗ Z) :
    (((f ≫ η_ X (Xᘁ) ▷ Y ▷ Z) ≫ (α_ X R Y).hom ▷ Z) ≫ slide X (R ⊗ Y) Z) ≫
        (α_ R Y (X ⊗ Z)).hom =
    (f ≫ (λ_ Y).hom ▷ Z) ≫ (λ_ (Y ⊗ Z)).inv ≫ rotationCup p X ▷ (Y ⊗ Z) ≫
      (α_ R X (Y ⊗ Z)).hom ≫ R ◁ (r.θ.hom.app X ▷ (Y ⊗ Z) ≫ pass X Y Z) := by
  calc
    _ = (f ≫ (λ_ Y).hom ▷ Z) ≫ (λ_ (Y ⊗ Z)).inv ≫
        (η_ X (Xᘁ) ≫ (β_ R X).inv) ▷ (Y ⊗ Z) ≫
        (α_ R X (Y ⊗ Z)).hom ≫ R ◁ pass X Y Z := by
      unfold pass slide
      rw [braiding_tensor_left_inv]
      monoidal
    _ = _ := by rw [rotated_twist r]; monoidal

theorem cup_bend (f : D ⟶ (𝟙_ C ⊗ Y) ⊗ Z) :
    bend (pivotalCap p X)
        (((f ≫ η_ X (Xᘁ) ▷ Y ▷ Z) ≫ (α_ X R Y).hom ▷ Z) ≫ slide X (R ⊗ Y) Z) =
      r.θ.hom.app X ▷ D ≫ X ◁ (f ≫ (λ_ Y).hom ▷ Z) ≫ pass X Y Z := by
  let a : ExactPairing R X := @exactPairingCongrRight C _ _ R X (Rᘁ : C)
    (RightRigidCategory.rightDual R).exact ((p).iso.app X)
  rw [bend,cup_pass r]
  let t : X ⟶ X := r.θ.hom.app X
  refine (bend_cup a _ (t ▷ (Y ⊗ Z) ≫ pass X Y Z)).trans ?_
  rw [whisker_exchange_assoc]

namespace Operator

theorem cup_good (X : C) :
    Good (unit r) ((positive r X).pair (incomingDual r X)) (η_ X (Xᘁ)) := by
  intro Y P U V f hf
  have h := P.add_first (.atom X) (unit_out P hf)
  have ht := P.pre ((Framed.framing r (.atom X)).tensor (Framed.refl r U)) h
  rw [tensorIso_hom,Iso.refl_hom,tensorHom_id] at ht
  change P.holds ((Word.atom X).pair U) ((Word.atom X).pair V)
    (bend (pivotalCap p X)
      (((f ≫ η_ X (Xᘁ) ▷ Y ▷ V.obj) ≫ (α_ X (Xᘁ : C) Y).hom ▷ V.obj) ≫
        slide X ((Xᘁ : C) ⊗ Y) V.obj))
  rw [cup_bend]
  exact ht

end Operator

end CatLib.Frobenius.Alexander
