/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:24:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Regular
public import CatLib.TensorCategory.Module.CanonicalDimensionInterpolation

/-! # Normalization of symmetric Frobenius algebras by their regular trace -/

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

variable [c : ComonObj A] (frob : IsFrobeniusAlgebraObject A)
local notation "t" => ComonObj.counit (X := A)
local notation "s" => ComonObj.comul (X := A)
include frob

theorem pairing_iso : IsIso (toDual t) := by
  let u := CanonicalAlgebra.frobeniusPairing frob
  let e := rightDualIso u (RightRigidCategory.rightDual A).exact
  have eq : toDual t = e.hom := by
    apply (cancel_mono (λ_ D).inv).mp
    rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
      ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
    apply congrArg
    rw [toDual_evaluation]
    exact (rightDualIso_evaluation u (RightRigidCategory.rightDual A).exact).symm
  rw [eq]
  infer_instance

theorem comul_action : s ≫ A ◁ toDual t = regularAction A := by
  apply (tensorRightHomEquiv A A D A).symm.injective
  rw [regularAction,Equiv.symm_apply_apply]
  change (s ≫ A ◁ toDual t) ▷ A ≫ (α_ A D A).hom ≫ A ◁ ε_ A D ≫ (ρ_ A).hom = _
  rw [comp_whiskerRight,Category.assoc,associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc,toDual_evaluation,whiskerLeft_comp,Category.assoc,
    ← reassoc_of% frob.2,ComonObj.comul_counit_assoc,Iso.inv_hom_id,Category.comp_id]

theorem trace_window (sym : Symmetric p (toDual t)) :
    regularTrace p A = s ≫ μ[A] ≫ t := by
  rw [regularTrace,← comul_action frob,Category.assoc,whisker_exchange_assoc]
  have eq : pivot p A ▷ A ≫ E ◁ toDual t ≫ ε_ D E = μ[A] ≫ t := by
    rw [← rightAdjointMate_comp_evaluation,← comp_whiskerRight_assoc]
    change (p.iso.hom.app A ≫ (toDual t)ᘁ) ▷ A ≫ ε_ A D = _
    rw [show p.iso.hom.app A ≫ (toDual t)ᘁ = _ from sym]
    exact toDual_evaluation (A := A) t
  rw [eq]

/-- On a symmetric Frobenius algebra, special normalization is equivalent
to the counit being the trace of left multiplication. -/
theorem normalized_iff (sym : Symmetric p (toDual t)) :
    s ≫ μ[A] = 𝟙 A ↔ regularTrace p A = t := by
  rw [trace_window p frob sym]
  constructor
  · intro h
    rw [← Category.assoc,h,Category.id_comp]
  intro w
  have := pairing_iso frob
  apply (cancel_mono (toDual t)).mp
  apply (cancel_mono (λ_ D).inv).mp
  rw [Category.id_comp, ← tensorRightHomEquiv_whiskerRight_comp_evaluation,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  apply congrArg
  rw [comp_whiskerRight,Category.assoc,toDual_evaluation,comp_whiskerRight,
    Category.assoc,MonObj.mul_assoc_assoc,← reassoc_of% frob.2,w]

/-- Kong–Runkel, Lemma 2.3(ii). -/
theorem nondegenerate_of_normalized (sym : Symmetric p (toDual t))
    (norm : s ≫ μ[A] = 𝟙 A) : IsIso (toDual (regularTrace p A)) := by
  rw [(normalized_iff p frob sym).mp norm]
  exact pairing_iso frob

end CatLib.FrobeniusPairing
