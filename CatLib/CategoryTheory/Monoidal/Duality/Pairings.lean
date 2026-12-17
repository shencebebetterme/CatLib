/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings

/-! # Two-sided dual pairings -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The same dual object with pairings in the two different orders. -/
structure Pairings (X : C) where
  dual : C
  forward : ExactPairing X dual
  backward : ExactPairing dual X

namespace Pairings

@[instance_reducible] def right {X : C} (P : Pairings X) : HasRightDual X := { rightDual := P.dual, exact := P.forward }
@[instance_reducible] def left {X : C} (P : Pairings X) : HasRightDual P.dual := { rightDual := X, exact := P.backward }

def tensor {X Y : C} (P : Pairings X) (Q : Pairings Y) : Pairings (X ⊗ Y) where
  dual := Q.dual ⊗ P.dual
  forward := @ExactPairing.tensor C _ _ X Y P.dual Q.dual P.forward Q.forward
  backward := @ExactPairing.tensor C _ _ Q.dual P.dual Y X Q.backward P.backward

def unit : Pairings (𝟙_ C) := ⟨𝟙_ C, exactPairingUnit, exactPairingUnit⟩

private theorem comparison_trans {X : C} (p q r : HasRightDual X) :
    (rightDualIso p.exact q.exact).hom ≫ (rightDualIso q.exact r.exact).hom =
      (rightDualIso p.exact r.exact).hom := by
  change @rightAdjointMate C _ _ X X q p (𝟙 X) ≫ @rightAdjointMate C _ _ X X r q (𝟙 X) = _
  rw [← @comp_rightAdjointMate C _ _ X X X r q p, Category.comp_id]
  rfl

private theorem comparison_tensor {X Y : C} (p p' : HasRightDual X) (q q' : HasRightDual Y) :
    (rightDualIso (@hasRightDualTensor C _ _ X Y p q).exact
        (@hasRightDualTensor C _ _ X Y p' q').exact).hom =
      (rightDualIso q.exact q'.exact).hom ⊗ₘ (rightDualIso p.exact p'.exact).hom := by
  have h := @tensorPairing_rightMate C _ _ X X Y Y p' p q' q (𝟙 X) (𝟙 Y)
  change @rightAdjointMate C _ _ (X ⊗ Y) (X ⊗ Y) (@hasRightDualTensor C _ _ X Y p' q')
    (@hasRightDualTensor C _ _ X Y p q) (𝟙 (X ⊗ Y)) =
      @rightAdjointMate C _ _ Y Y q' q (𝟙 Y) ⊗ₘ @rightAdjointMate C _ _ X X p' p (𝟙 X)
  rw [show (𝟙 X ⊗ₘ 𝟙 Y) = 𝟙 (X ⊗ Y) by simp] at h
  exact h

variable [RightRigidCategory C]

/-- Comparison with the chosen right dual. -/
def firstIso {X : C} (P : Pairings X) : Xᘁ ≅ P.dual :=
  rightDualIso (RightRigidCategory.rightDual X).exact P.forward

/-- Comparison of the reverse pairing with the chosen right dual of D. -/
def secondIso {X : C} (P : Pairings X) : X ≅ P.dualᘁ :=
  rightDualIso P.backward (RightRigidCategory.rightDual P.dual).exact

def liftIso {X : C} (P : Pairings X) : X ≅ (doubleDual C).obj X :=
  P.secondIso ≪≫ dualIso P.firstIso

/-- Regard a lift as the reverse pairing obtained by transport along its component. -/
def ofLift {X : C} (s : X ≅ (doubleDual C).obj X) : Pairings X where
  dual := Xᘁ
  forward := (RightRigidCategory.rightDual X).exact
  backward := @exactPairingCongrRight C _ _ (Xᘁ : C) X ((Xᘁ : C)ᘁ : C) (RightRigidCategory.rightDual (Xᘁ : C)).exact s

theorem liftIso_ofLift {X : C} (s : X ≅ (doubleDual C).obj X) : (ofLift s).liftIso = s := by
  have h : (ofLift s).firstIso = Iso.refl _ := rightDualIso_id _
  have ev := rightDualIso_evaluation (ofLift s).backward (RightRigidCategory.rightDual (Xᘁ : C)).exact
  change (ofLift s).secondIso.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ) = s.hom ▷ (Xᘁ : C) ≫ _ at ev
  have ms := congrArg (tensorRightHomEquiv X (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (𝟙_ C)) ev
  have he : (ofLift s).secondIso = s := by
    apply Iso.ext
    apply (cancel_mono (λ_ ((Xᘁ : C)ᘁ : C)).inv).mp
    simpa only [tensorRightHomEquiv_whiskerRight_comp_evaluation] using ms
  apply Iso.ext
  simp [liftIso, he, h, dualIso, rightAdjointMate_id]
  exact Category.comp_id s.hom

private theorem firstIso_tensor {X Y : C} (P : Pairings X) (Q : Pairings Y) :
    (P.tensor Q).firstIso.hom = (rightDualTensorIso X Y).hom ≫ (Q.firstIso.hom ⊗ₘ P.firstIso.hom) := by
  let x := RightRigidCategory.rightDual X
  let y := RightRigidCategory.rightDual Y
  exact (comparison_trans (RightRigidCategory.rightDual _) (@hasRightDualTensor C _ _ X Y x y)
    (P.tensor Q).right).symm.trans ((rightDualTensorIso X Y).hom ≫= comparison_tensor x P.right y Q.right)

private theorem secondIso_tensor {X Y : C} (P : Pairings X) (Q : Pairings Y) :
    (P.tensor Q).secondIso.hom ≫ (rightDualTensorIso Q.dual P.dual).hom =
      P.secondIso.hom ⊗ₘ Q.secondIso.hom := by
  exact (comparison_trans (P.tensor Q).left (RightRigidCategory.rightDual _)
    (@hasRightDualTensor C _ _ Q.dual P.dual (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _))).trans
    (comparison_tensor Q.left (RightRigidCategory.rightDual _) P.left (RightRigidCategory.rightDual _))

/-- Tensoring the two exact pairings gives precisely the canonical tensor of
their double-dual lift isomorphisms. -/
theorem liftIso_tensor {X Y : C} (P : Pairings X) (Q : Pairings Y) :
    (P.tensor Q).liftIso = (P.liftIso ⊗ᵢ Q.liftIso) ≪≫ doubleDualTensor X Y := by
  apply Iso.ext
  let r := rightDualTensorIso (Yᘁ : C) (Xᘁ : C)
  have nat := rightDualTensor_natural Q.firstIso.hom P.firstIso.hom
  have mate : (Q.firstIso.hom ⊗ₘ P.firstIso.hom)ᘁ =
      (rightDualTensorIso Q.dual P.dual).hom ≫ (P.firstIso.homᘁ ⊗ₘ Q.firstIso.homᘁ) ≫ r.inv := by
    apply (cancel_mono r.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using nat
  change (P.tensor Q).secondIso.hom ≫ (P.tensor Q).firstIso.homᘁ =
    ((P.secondIso.hom ≫ P.firstIso.homᘁ) ⊗ₘ (Q.secondIso.hom ≫ Q.firstIso.homᘁ)) ≫
      r.inv ≫ (rightDualTensorIso X Y).homᘁ
  rw [firstIso_tensor, comp_rightAdjointMate, mate]
  simp only [Category.assoc]
  rw [← Category.assoc (P.tensor Q).secondIso.hom, secondIso_tensor,
    ← Category.assoc (P.secondIso.hom ⊗ₘ Q.secondIso.hom), tensorHom_comp_tensorHom]

/-- A map and its reverse mate preserve the two presentations precisely as
needed for a map of double-dual lifts. -/
theorem liftIso_natural {X Y : C} (P : Pairings X) (Q : Pairings Y) (f : X ⟶ Y) (g : Q.dual ⟶ P.dual)
    (h : @rightAdjointMate C _ _ X Y P.right Q.right f = g)
    (k : @rightAdjointMate C _ _ Q.dual P.dual Q.left P.left g = f) :
    f ≫ Q.liftIso.hom = P.liftIso.hom ≫ (doubleDual C).map f := by
  have h₁ := rightMate_with_pairings (RightRigidCategory.rightDual X) P.right
    (RightRigidCategory.rightDual Y) Q.right f
  change fᘁ ≫ P.firstIso.hom = Q.firstIso.hom ≫ _ at h₁
  rw [h] at h₁
  have h₂ := rightMate_with_pairings Q.left (RightRigidCategory.rightDual Q.dual)
    P.left (RightRigidCategory.rightDual P.dual) g
  change _ ≫ Q.secondIso.hom = P.secondIso.hom ≫ gᘁ at h₂
  rw [k] at h₂
  have hh := congrArg rightAdjointMate h₁
  simp only [comp_rightAdjointMate] at hh
  change f ≫ Q.secondIso.hom ≫ Q.firstIso.homᘁ = (P.secondIso.hom ≫ P.firstIso.homᘁ) ≫ _
  rw [← Category.assoc, h₂, Category.assoc, ← hh, ← Category.assoc]
  rfl

end Pairings

end CatLib.FusionCenter
