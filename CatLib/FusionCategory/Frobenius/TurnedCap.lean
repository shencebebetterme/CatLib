/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:04:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MixedSlide
public import CatLib.FusionCategory.Frobenius.Orientation

/-! # Recovering the pivotal cap from the mixed crossing -/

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

local notation "p" => r.toBraidingTwist.toPivotal

theorem cap_turn (X : C) :
    pivotalCap p X = Orientation.transpose r (ε_ X (Xᘁ)) := by
  have e := rightDualIso_evaluation (BraidedCategory.exactPairing_swap X (Xᘁ : C))
    (RightRigidCategory.rightDual (Xᘁ : C)).exact
  change (drinfeldIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) _ =
    (β_ X (Xᘁ : C)).hom ≫ ε_ X _ at e
  change (r.θ.hom.app X ≫ (drinfeldIso X).hom) ▷ (Xᘁ : C) ≫ ε_ _ _ = _
  rw [comp_whiskerRight,Category.assoc,e]
  rfl

theorem inverse_cross_cap (X : C) :
    (β_ (Xᘁ : C) X).inv ≫ ε_ X (Xᘁ) = r.θ.hom.app X ▷ (Xᘁ : C) ≫ pivotalCap p X := by
  let D := (Xᘁ : C)
  let t : X ≅ X := r.θ.app X
  let u : D ≅ D := r.θ.app D
  have ht : u.hom ▷ X ≫ ε_ X D = D ◁ t.hom ≫ ε_ X D := by
    have h := rightAdjointMate_comp_evaluation (show X ⟶ X from r.θ.hom.app X)
    erw [r.ribbon X] at h
    exact h
  have he : u.hom ▷ X ≫ (β_ D X).hom ≫ pivotalCap p X = ε_ X D := by
    rw [cap_turn]
    exact Orientation.transpose_twice r (ε_ X D)
  change (β_ D X).inv ≫ ε_ X D = t.hom ▷ D ≫ pivotalCap p X
  apply (cancel_epi (u.hom ▷ X ≫ (β_ D X).hom)).mp
  rw [Category.assoc,Iso.hom_inv_id_assoc,ht,Category.assoc,← braiding_naturality_right_assoc,
    ← whisker_exchange_assoc,he]

namespace Operator

theorem pivotal_cap_good (X : C) :
    Good ((positive r X).pair (incomingDual r X)) (unit r) (pivotalCap p X) := by
  have h := (positive_negative r (pivotalCap p X) X).1.comp (cap_good r X)
  rw [inverse_cross_cap r] at h
  have ht := ((output_good (Framed.framing r (.atom X)).symm).whiskerRight
    (incomingDual r X)).comp h
  change Good _ _ ((r.θ.app X).inv ▷ (Xᘁ : C) ≫ (r.θ.app X).hom ▷ (Xᘁ : C) ≫
    pivotalCap p X) at ht
  rw [← Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,Category.id_comp] at ht
  exact ht

end Operator

end CatLib.Frobenius.Alexander
