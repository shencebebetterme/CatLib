/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:29:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Isomorphism
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The regular trace with the loop on the left -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory MonoidalCategory MonObj FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (p : PivotalStructure C) {A : C} [MonObj A]
local notation "D" => (Aᘁ : C)
local notation "E" => ((Aᘁ : C)ᘁ : C)

variable (A) in
@[instance_reducible] def reversePairing : ExactPairing D A :=
  exactPairingCongrRight (show A ≅ E from p.iso.app A)

variable (A) in
def rightAction : A ⟶ D ⊗ A :=
  letI := reversePairing p A
  tensorLeftHomEquiv A D A A μ[A]

variable (A) in
/-- Trace of right multiplication, as in the diagram of Kong–Runkel (1.1). -/
def rightTrace : A ⟶ 𝟙_ C := rightAction p A ≫ ε_ A D

theorem action_mul_right :
    μ[A] ≫ rightAction p A =
      rightAction p A ▷ A ≫ (α_ D A A).hom ≫ D ◁ μ[A] := by
  let := reversePairing p A
  change μ[A] ≫ tensorLeftHomEquiv A D A A μ[A] =
    tensorLeftHomEquiv A D A A μ[A] ▷ A ≫ (α_ D A A).hom ≫ D ◁ μ[A]
  dsimp [tensorLeftHomEquiv]
  rw [leftUnitor_inv_naturality_assoc,whisker_exchange_assoc]
  calc
    _ = 𝟙 (A ⊗ A) ⊗≫ η_ D A ▷ A ▷ A ⊗≫ D ◁ (A ◁ μ[A] ≫ μ[A]) := by monoidal
    _ = _ := by rw [MonObj.mul_assoc_flip]; monoidal

theorem reflected_matrix :
    (rightAction p A ⊗ₘ rightAction p A) ≫
      (𝟙 ((D ⊗ A) ⊗ D ⊗ A) ⊗≫ D ◁ ((reversePairing p A).evaluation' ▷ A) ⊗≫ ε_ A D) =
        μ[A] ≫ rightTrace p A := by
  let := reversePairing p A
  have act : A ◁ rightAction p A ≫ (α_ A D A).inv ≫ ε_ D A ▷ A ≫ (λ_ A).hom =
      μ[A] := (tensorLeftHomEquiv A D A A).symm_apply_apply μ[A]
  rw [MonoidalCategory.tensorHom_def,Category.assoc,rightTrace,← Category.assoc μ[A],action_mul_right]
  calc
    _ = rightAction p A ▷ A ⊗≫
        D ◁ (A ◁ rightAction p A ≫ (α_ A D A).inv ≫ ε_ D A ▷ A ≫ (λ_ A).hom) ⊗≫
        ε_ A D := by monoidal
    _ = _ := by rw [act]; monoidal

omit [MonObj A] in
theorem reverse_matrix_eval :
    ((D ◁ pivot p A) ⊗ₘ (D ◁ pivot p A)) ≫ matrixForm p D ▷ (D ⊗ E) ≫
      ε_ (D ⊗ E) ((D ⊗ E)ᘁ) =
        𝟙 ((D ⊗ A) ⊗ D ⊗ A) ⊗≫ D ◁ ((reversePairing p A).evaluation' ▷ A) ⊗≫ ε_ A D := by
  have endCap : D ◁ pivot p A ≫ pivot p D ▷ E ≫ ε_ E (Eᘁ) = ε_ A D := by
    have w : pivot p D = (p.iso.inv.app A)ᘁ :=
      pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) A
    erw [w,rightAdjointMate_comp_evaluation,← whiskerLeft_comp_assoc]
    change D ◁ (p.iso.hom.app A ≫ p.iso.inv.app A) ≫ ε_ A D = _
    rw [p.iso.hom_inv_id_app,whiskerLeft_id,Category.id_comp]
  rw [matrix_eval,MonoidalCategory.tensorHom_def]
  have cap : (reversePairing p A).evaluation' = pivot p A ▷ D ≫ ε_ D E := rfl
  rw [cap]
  calc
    _ = 𝟙 ((D ⊗ A) ⊗ D ⊗ A) ⊗≫
        D ◁ (pivot p A ▷ D ▷ A ≫ (E ⊗ D) ◁ pivot p A ≫ ε_ D E ▷ E) ⊗≫
        pivot p D ▷ E ≫ ε_ E (Eᘁ) := by monoidal
    _ = _ := by
      rw [whisker_exchange]
      conv => rhs; rw [← endCap]
      monoidal

theorem right_symmetric : Symmetric p (toDual (rightTrace p A)) := by
  let g := rightAction p A ≫ D ◁ pivot p A
  have eq : toDual (rightTrace p A) = g ≫ matrixForm p D ≫ gᘁ := by
    apply (cancel_mono (λ_ D).inv).mp
    rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
      ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
    apply congrArg
    rw [toDual_evaluation,comp_whiskerRight g,comp_whiskerRight (matrixForm p D),Category.assoc,Category.assoc,
      rightAdjointMate_comp_evaluation,← whisker_exchange_assoc,← tensorHom_def_assoc]
    unfold g
    rw [← tensorHom_comp_tensorHom,Category.assoc,reverse_matrix_eval,reflected_matrix]
  rw [eq]
  exact (matrix_symmetric p D).pullback _

end CatLib.FrobeniusPairing
