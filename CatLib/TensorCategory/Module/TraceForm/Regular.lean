/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:24:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Matrix
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Pivotal trace of the regular action -/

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
def regularAction : A ⟶ A ⊗ D := tensorRightHomEquiv A A D A μ[A]

variable (A) in
/-- Close the rightmost strand of multiplication with the pivot. -/
def regularTrace : A ⟶ 𝟙_ C :=
  regularAction A ≫ pivot p A ▷ D ≫ ε_ D E

theorem trace_unit :
    η[A] ≫ regularTrace p A = (p.dim A).asHom := by
  have h : η[A] ≫ regularAction A = η_ A D := by
    dsimp [regularAction,tensorRightHomEquiv]
    calc
      _ = η_ A D ⊗≫ (η[A] ▷ A ≫ μ[A]) ▷ D := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
        monoidal
      _ = _ := by rw [MonObj.one_mul]; monoidal
  rw [regularTrace,← Category.assoc,h]
  rfl

theorem regular_action_mul :
    μ[A] ≫ regularAction A =
      A ◁ regularAction A ≫ (α_ A A D).inv ≫ μ[A] ▷ D := by
  dsimp [regularAction,tensorRightHomEquiv]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  calc
    _ = 𝟙 (A ⊗ A) ⊗≫ A ◁ (A ◁ η_ A D) ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ D := by monoidal
    _ = _ := by rw [MonObj.mul_assoc]; monoidal

theorem trace_matrix :
    (regularAction A ⊗ₘ regularAction A) ≫ matrixForm p A ▷ (A ⊗ D) ≫
      ε_ (A ⊗ D) ((A ⊗ D)ᘁ) = μ[A] ≫ regularTrace p A := by
  have act : regularAction A ▷ A ≫ (α_ A D A).hom ≫ A ◁ ε_ A D ≫ (ρ_ A).hom =
      μ[A] := (tensorRightHomEquiv A A D A).symm_apply_apply μ[A]
  rw [matrix_eval,tensorHom_def',Category.assoc,regularTrace,← Category.assoc μ[A],regular_action_mul]
  calc
    _ = A ◁ regularAction A ⊗≫
        (regularAction A ▷ A ≫ (α_ A D A).hom ≫ A ◁ ε_ A D ≫ (ρ_ A).hom) ▷ D ⊗≫
        pivot p A ▷ D ≫ ε_ D E := by monoidal
    _ = _ := by rw [act]; monoidal

theorem trace_transpose :
    toDual (regularTrace p A) =
      regularAction A ≫ matrixForm p A ≫ (regularAction A)ᘁ := by
  apply (cancel_mono (λ_ D).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  apply congrArg
  rw [toDual_evaluation,comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,
    rightAdjointMate_comp_evaluation,← whisker_exchange_assoc,← tensorHom_def_assoc]
  exact (trace_matrix p).symm

theorem trace_symmetric : Symmetric p (toDual (regularTrace p A)) := by
  rw [trace_transpose]
  exact (matrix_symmetric p A).pullback _

end CatLib.FrobeniusPairing
