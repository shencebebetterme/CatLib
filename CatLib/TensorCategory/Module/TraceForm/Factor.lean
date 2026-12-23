/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:53:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Isomorphism
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Restriction of the regular trace to algebra factors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits FrobeniusPairing FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A two-sided direct factor. The inclusion need not preserve the unit. -/
structure AlgebraFactor (A B : C) [MonObj A] [MonObj B] where
  inc : B ⟶ A
  proj : A ⟶ B
  split : inc ≫ proj = 𝟙 B
  left : A ◁ inc ≫ μ[A] = proj ▷ B ≫ μ[B] ≫ inc
  right : inc ▷ A ≫ μ[A] = B ◁ proj ≫ μ[B] ≫ inc

namespace AlgebraFactor
variable {A B : C} [MonObj A] [MonObj B] (e : AlgebraFactor A B)
attribute [reassoc (attr := simp)] split

variable [RightRigidCategory C] (p : PivotalStructure C)

theorem action :
    e.inc ≫ regularAction A = regularAction B ≫ e.inc ▷ (Bᘁ : C) ≫ A ◁ e.projᘁ := by
  dsimp [regularAction,tensorRightHomEquiv]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc,← whisker_exchange_assoc]
  calc
    _ = 𝟙 B ⊗≫ B ◁ η_ A (Aᘁ) ⊗≫ (e.inc ▷ A ≫ μ[A]) ▷ (Aᘁ : C) := by monoidal
    _ = 𝟙 B ⊗≫ B ◁ (η_ A (Aᘁ) ≫ e.proj ▷ (Aᘁ : C)) ⊗≫
        (μ[B] ≫ e.inc) ▷ (Aᘁ : C) := by rw [e.right]; monoidal
    _ = _ := by
      rw [← coevaluation_comp_rightAdjointMate,← whisker_exchange e.inc,
        ← whisker_exchange_assoc μ[B]]
      monoidal

theorem trace : e.inc ≫ regularTrace p A = regularTrace p B := by
  unfold regularTrace
  rw [← Category.assoc,e.action,Category.assoc,Category.assoc,cap_natural,
    ← comp_whiskerRight_assoc,e.split,id_whiskerRight,Category.id_comp]

theorem transpose :
    e.inc ≫ toDual (regularTrace p A) = toDual (regularTrace p B) ≫ e.projᘁ := by
  apply (cancel_mono (λ_ (Aᘁ : C)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  apply congrArg
  rw [comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,
    toDual_evaluation,rightAdjointMate_comp_evaluation,← whisker_exchange_assoc,
    toDual_evaluation,← Category.assoc,e.right,Category.assoc,Category.assoc,e.trace]

theorem transpose_proj :
    e.proj ≫ toDual (regularTrace p B) = toDual (regularTrace p A) ≫ e.incᘁ := by
  apply (cancel_mono (λ_ (Bᘁ : C)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  apply congrArg
  rw [comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,
    toDual_evaluation,rightAdjointMate_comp_evaluation,← whisker_exchange_assoc,
    toDual_evaluation,← Category.assoc (A ◁ e.inc),e.left,Category.assoc,Category.assoc,e.trace]

include e in
theorem nondegenerate (h : Nondegenerate p A) : Nondegenerate p B := by
  let : IsIso (toDual (regularTrace p A)) := h
  refine ⟨⟨e.projᘁ ≫ inv (toDual (regularTrace p A)) ≫ e.proj,?_,?_⟩⟩
  · rw [← Category.assoc,← e.transpose,Category.assoc,IsIso.hom_inv_id_assoc,e.split]
  · rw [Category.assoc,Category.assoc,e.transpose_proj,IsIso.inv_hom_id_assoc,
      ← comp_rightAdjointMate,e.split,rightAdjointMate_id]

omit [RightRigidCategory C] in
theorem inc_mono : Mono e.inc :=
  ⟨fun f g h => by simpa using congrArg (· ≫ e.proj) h⟩

end AlgebraFactor
end CatLib
