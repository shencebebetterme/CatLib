/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:09:26 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RelativeEndFormula
public import CatLib.TensorCategory.Module.DualLeftModule

/-! # The pivotal identification of the double dual respects left actions -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing.LeftEnd
open CategoryTheory Limits MonoidalCategory MonObj FusionCenter RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  {p : PivotalStructure C} {A : C} [MonObj A] (h : Nondegenerate p A)
  {M : C} [ModObj A M]
local notation "R" => dualOfLeft A M
local notation "J" => (Mᘁ : C)
local notation "D" => ((Mᘁ : C)ᘁ : C)
local notation "μM" => ModObj.smul (M := A) (X := M)
variable {H : C} (a : ModuleInternalHom C (dualOfLeft A M) (dualOfLeft A M) H)

omit [IsAlgClosed k] in
variable (p M) in
theorem cap :
    letI := reversePairing p (Mᘁ : C)
    ε_ (D) (J) = (J) ◁ p.iso.inv.app M ≫ ε_ M J := by
  let := reversePairing p (Mᘁ : C)
  change p.iso.hom.app (J) ▷ (D) ≫ ε_ (D) ((D)ᘁ) = _
  rw [pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) M]
  exact rightAdjointMate_comp_evaluation (p.iso.inv.app M)

omit [IsAlgClosed k] in
variable (p A M) in
theorem action :
    letI := MatrixEnd.left k p (R).A
    dualActionMap (R) ≫ p.iso.inv.app M = A ◁ p.iso.inv.app M ≫ μM := by
  let := MatrixEnd.left k p (R).A
  let := reversePairing p (J)
  let : HasLeftDual (J) := { leftDual := M, exact := inferInstanceAs (ExactPairing M (J)) }
  apply (cancel_mono (ρ_ M).inv).mp
  erw [← tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := J),
    ← tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := J)]
  apply congrArg
  have w : (J) ◁ dualActionMap (R) ≫ ε_ (D) (J) =
      (α_ (J) A (D)).inv ≫ rightDualAction A M ▷ (D) ≫ ε_ (D) (J) :=
    dualActionMap_eval (R)
  erw [whiskerLeft_comp,Category.assoc,← cap k p M,w,cap k p M,
    ← whisker_exchange_assoc,rightDualAction_eval,whiskerLeft_comp,Category.assoc,
    associator_naturality_right_assoc,Iso.inv_hom_id_assoc]
  rfl

omit [IsAlgClosed k] in
theorem lower_balanced (p : PivotalStructure C) {X : C} {f : (J) ⊗ M ⟶ X}
    (b : relativeTensor.Balanced (R).action f) :
    letI := MatrixEnd.left k p (R).A
    letI := dualAction (R)
    relativeTensor.Balanced (R).action (N := ᘁ(R).A) ((J) ◁ p.iso.inv.app M ≫ f) := by
  let := MatrixEnd.left k p (R).A
  let := dualAction (R)
  change rightDualAction A M ▷ (D) ≫ (J) ◁ p.iso.inv.app M ≫ f =
    ((α_ (J) A (D)).hom ≫ (J) ◁ dualActionMap (R)) ≫ (J) ◁ p.iso.inv.app M ≫ f
  have w : rightDualAction A M ▷ M ≫ f = ((α_ (J) A M).hom ≫ (J) ◁ μM) ≫ f := b
  erw [← whisker_exchange_assoc,w,Category.assoc,Category.assoc,
    ← whiskerLeft_comp_assoc (J) (dualActionMap (R)),action k p A M,whiskerLeft_comp,
    associator_naturality_right_assoc]
  simp only [Category.assoc]

omit [IsAlgClosed k] in
theorem raise_balanced (p : PivotalStructure C) {X : C} {f : (J) ⊗ (D) ⟶ X}
    (b : letI := MatrixEnd.left k p (R).A
         letI := dualAction (R)
         relativeTensor.Balanced (R).action (N := ᘁ(R).A) f) :
    relativeTensor.Balanced (R).action (N := M) ((J) ◁ p.iso.hom.app M ≫ f) := by
  let := MatrixEnd.left k p (R).A
  let := dualAction (R)
  have eq : A ◁ p.iso.hom.app M ≫ dualActionMap (R) = μM ≫ p.iso.hom.app M := by
    apply (cancel_mono (p.iso.inv.app M)).mp
    erw [Category.assoc,action k p A M,← whiskerLeft_comp_assoc,p.iso.hom_inv_id_app,
      whiskerLeft_id,Category.id_comp,Category.assoc,p.iso.hom_inv_id_app,Category.comp_id]
  change rightDualAction A M ▷ M ≫ (J) ◁ p.iso.hom.app M ≫ f =
    ((α_ (J) A M).hom ≫ (J) ◁ μM) ≫ (J) ◁ p.iso.hom.app M ≫ f
  have w : rightDualAction A M ▷ (D) ≫ f =
      ((α_ (J) A (D)).hom ≫ (J) ◁ dualActionMap (R)) ≫ f := b
  erw [← whisker_exchange_assoc,w,Category.assoc,Category.assoc,
    ← whiskerLeft_comp_assoc (J) μM,← eq,whiskerLeft_comp,
    associator_naturality_right_assoc]
  simp only [Category.assoc,whiskerLeft_comp,dualActionMap]

end CatLib.FrobeniusPairing.LeftEnd
