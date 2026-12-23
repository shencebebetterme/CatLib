/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:26:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Canonical
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Naturality of the normalized Frobenius structure -/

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

variable {B : C} [MonObj B]

theorem action_natural (f : A ⟶ B) [IsMonHom f] :
    f ≫ regularAction B ≫ B ◁ fᘁ = regularAction A ≫ f ▷ D := by
  dsimp [regularAction,tensorRightHomEquiv]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc,
    ← whisker_exchange,← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc,coevaluation_comp_rightAdjointMate,← whisker_exchange_assoc]
  calc
    _ = 𝟙 A ⊗≫ A ◁ η_ A D ⊗≫ ((f ⊗ₘ f) ≫ μ[B]) ▷ D := by rw [tensorHom_def']; monoidal
    _ = _ := by rw [← IsMonHom.mul_hom]; monoidal

omit [MonObj A] [MonObj B] in
theorem cap_natural (f : A ⟶ B) :
    A ◁ fᘁ ≫ pivot p A ▷ D ≫ ε_ D E =
      f ▷ (Bᘁ : C) ≫ pivot p B ▷ (Bᘁ : C) ≫ ε_ (Bᘁ : C) ((Bᘁ : C)ᘁ : C) := by
  have eq : f ≫ pivot p B = pivot p A ≫ (fᘁ)ᘁ := p.iso.hom.naturality f
  rw [whisker_exchange_assoc,← rightAdjointMate_comp_evaluation,
    ← comp_whiskerRight_assoc,← eq,comp_whiskerRight,Category.assoc]

variable (e : A ≅ B) [IsMonHom e.hom]

theorem trace_natural : e.hom ≫ regularTrace p B = regularTrace p A := by
  unfold regularTrace
  rw [show regularAction B = regularAction B ≫ B ◁ e.homᘁ ≫ B ◁ e.invᘁ by
    rw [← whiskerLeft_comp,← comp_rightAdjointMate,Iso.inv_hom_id,
      rightAdjointMate_id,whiskerLeft_id,Category.comp_id]]
  rw [Category.assoc,Category.assoc,cap_natural,← Category.assoc,← Category.assoc,
    Category.assoc e.hom,action_natural,Category.assoc,← comp_whiskerRight_assoc,Iso.hom_inv_id,
    id_whiskerRight,Category.id_comp]

theorem transpose_natural :
    e.hom ≫ toDual (regularTrace p B) ≫ e.homᘁ = toDual (regularTrace p A) := by
  apply (cancel_mono (λ_ D).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  apply congrArg
  rw [comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,
    rightAdjointMate_comp_evaluation,← whisker_exchange_assoc,toDual_evaluation,
    ← tensorHom_def_assoc,← IsMonHom.mul_hom_assoc,trace_natural,toDual_evaluation]

include e in
theorem nondegenerate_iff_iso : Nondegenerate p A ↔ Nondegenerate p B := by
  unfold Nondegenerate
  rw [← transpose_natural p e]
  change IsIso (e.hom ≫ _ ≫ (dualIso e).hom) ↔ _
  simp

variable {p}
/-- Kong–Runkel, Lemma 2.3(iii). Every algebra isomorphism preserves
the canonical coproduct and counit. -/
theorem canonical_iso (a : Nondegenerate p A) (b : Nondegenerate p B) :
    letI := canonical a
    letI := canonical b
    IsComonHom e.hom := by
  let := canonical a
  let := canonical b
  refine ⟨trace_natural p e,?_⟩
  apply (cancel_mono (B ◁ (traceIso b).hom ≫ B ◁ (dualIso e).hom)).mp
  have t : e.hom ≫ (traceIso b).hom ≫ (dualIso e).hom = (traceIso a).hom :=
    transpose_natural p e
  have u : (canonical a).comul ≫ A ◁ (traceIso a).hom = regularAction A :=
    comul_action (canonical_frobenius a)
  have v : (canonical b).comul ≫ B ◁ (traceIso b).hom = regularAction B :=
    comul_action (canonical_frobenius b)
  change (e.hom ≫ (canonical b).comul) ≫ _ = ((canonical a).comul ≫ _) ≫ _
  rw [Category.assoc,← Category.assoc (canonical b).comul,v,Category.assoc (canonical a).comul,
    tensorHom_def',Category.assoc,← whiskerLeft_comp,← whisker_exchange,
    ← whiskerLeft_comp_assoc,t,← Category.assoc (canonical a).comul,u]
  exact action_natural e.hom

end CatLib.FrobeniusPairing
