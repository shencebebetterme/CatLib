/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:29:49 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Functor
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual

/-! # The natural comparison with the double dual -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

variable (F : C ⥤ D) [F.Monoidal]

@[reassoc] theorem comparison_cap (X : C) :
    (dualComparison F X).inv ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ) =
      μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫ η F :=
  rightDualIso_evaluation (mapExactPairing F X (Xᘁ : C))
    (RightRigidCategory.rightDual (F.obj X)).exact

@[reassoc] theorem comparison_mate {X Y : C} (f : X ⟶ Y) :
    (dualComparison F Y).inv ≫ (F.map f)ᘁ = F.map (fᘁ) ≫ (dualComparison F X).inv := by
  have h : ((dualComparison F Y).inv ≫ (F.map f)ᘁ) ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ) =
      (F.map (fᘁ) ≫ (dualComparison F X).inv) ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ) := by
    rw [comp_whiskerRight,comp_whiskerRight,assoc,assoc,rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc,comparison_cap,comparison_cap,μ_natural_left_assoc,
      μ_natural_right_assoc,← F.map_comp_assoc,← F.map_comp_assoc,rightAdjointMate_comp_evaluation]
  apply (cancel_mono (λ_ _).inv).mp
  simpa only [tensorRightHomEquiv_whiskerRight_comp_evaluation] using
    congrArg (tensorRightHomEquiv _ (F.obj X) ((F.obj X)ᘁ) (𝟙_ D)) h

@[reassoc] theorem comparison_natural {X Y : C} (f : X ⟶ Y) :
    F.map ((doubleDual C).map f) ≫ (doubleComparison F Y).hom =
      (doubleComparison F X).hom ≫ (doubleDual D).map (F.map f) := by
  have h : (F.map f)ᘁ ≫ (dualComparison F X).hom =
      (dualComparison F Y).hom ≫ F.map (fᘁ) := by
    apply (cancel_epi (dualComparison F Y).inv).mp
    rw [comparison_mate_assoc,Iso.inv_hom_id,Iso.inv_hom_id_assoc,comp_id]
  have t := congrArg rightAdjointMate h
  rw [comp_rightAdjointMate,comp_rightAdjointMate] at t
  change F.map ((fᘁ)ᘁ) ≫ (dualComparison F (Yᘁ : C)).inv ≫ (dualComparison F Y).homᘁ =
    ((dualComparison F (Xᘁ : C)).inv ≫ (dualComparison F X).homᘁ) ≫ ((F.map f)ᘁ)ᘁ
  rw [assoc,t,← comparison_mate_assoc]

/-- Two left duals provide a preimage under the double right dual. -/
def doublePreimage [LeftRigidCategory C] (X : C) :
    (doubleDual C).obj (ᘁ(ᘁX) : C) ≅ X :=
  (dualIso (rightDualIso (LeftRigidCategory.leftDual (ᘁX : C)).exact
    (RightRigidCategory.rightDual (ᘁ(ᘁX) : C)).exact)) ≪≫
    rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact (LeftRigidCategory.leftDual X).exact


end CatLib.FusionCenter.PivotalPair
