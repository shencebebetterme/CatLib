/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:12:02 +08:00
-/
module

public import CatLib.FusionCategory.Morita.LeftEndProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Kong–Runkel's projector and product for left modules -/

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
set_option quotPrecheck false
local notation "T" => relativeTensor (R).action (N := M)
local notation "πM" => relativeTensor.π (R).action (N := M)

theorem projector : project k h a ≫ embed k a p =
    lift h (R) ▷ M ≫ (α_ (J) A M).hom ≫ (J) ◁ μM := by
  let := MatrixEnd.left k p (R).A
  unfold project embed
  erw [Category.assoc,← Category.assoc (MatrixEnd.proj h a),MatrixEnd.projector k h a,
    Category.assoc,Category.assoc,← whiskerLeft_comp (J) (dualActionMap (R)),
    action k p A M,whiskerLeft_comp,← associator_naturality_right_assoc,
    whisker_exchange_assoc,← whiskerLeft_comp_assoc,p.iso.hom_inv_id_app,whiskerLeft_id,
    Category.id_comp]
  rfl

omit [IsAlgClosed k] in
theorem unit (p : PivotalStructure C) :
    ModuleInternalHom.identity a ≫ embed k a p = rotationCup p M := by
  unfold embed
  rw [← Category.assoc,MatrixEnd.unit]
  rfl

variable (M) in
def contract (p : PivotalStructure C) : ((J) ⊗ M) ⊗ ((J) ⊗ M) ⟶ (J) ⊗ M :=
  𝟙 (((J) ⊗ M) ⊗ ((J) ⊗ M)) ⊗≫ (J) ◁ bidualCap (show M ≅ (D) from p.iso.app M) ▷ M ⊗≫ 𝟙 ((J) ⊗ M)

omit [IsAlgClosed k] in
theorem mul (p : PivotalStructure C) : ModuleInternalHom.composition a a a ≫ embed k a p =
    (embed k a p ⊗ₘ embed k a p) ≫ contract k M p := by
  unfold embed
  rw [← Category.assoc,MatrixEnd.mul,Category.assoc,← tensorHom_comp_tensorHom_assoc]
  apply congrArg
  have e : (show (D) ⟶ M from p.iso.inv.app M) ▷ (J) ≫ bidualCap (show M ≅ (D) from p.iso.app M) = ε_ (J) (D) := by
    change p.iso.inv.app M ▷ (J) ≫ p.iso.hom.app M ▷ (J) ≫ ε_ (J) (D) = _
    erw [← comp_whiskerRight_assoc,p.iso.inv_hom_id_app,id_whiskerRight,Category.id_comp]
  let x : M ≅ (D) := p.iso.app M
  change (𝟙 (((J) ⊗ (D)) ⊗ ((J) ⊗ (D))) ⊗≫ (J) ◁ ε_ (J) (D) ▷ (D) ⊗≫ 𝟙 ((J) ⊗ (D))) ≫
    (J) ◁ x.inv = ((J) ◁ x.inv ⊗ₘ (J) ◁ x.inv) ≫ contract k M p
  unfold contract
  rw [tensorHom_def']
  calc
    _ = 𝟙 (((J) ⊗ (D)) ⊗ ((J) ⊗ (D))) ⊗≫
        (J) ◁ (ε_ (J) (D) ▷ (D) ≫ (𝟙_ C) ◁ x.inv) ⊗≫ 𝟙 ((J) ⊗ M) := by monoidal
    _ = _ := by
      have u : x.inv ▷ (J) ≫ bidualCap x = ε_ (J) (D) := e
      rw [← whisker_exchange,← u]
      monoidal

end CatLib.FrobeniusPairing.LeftEnd
