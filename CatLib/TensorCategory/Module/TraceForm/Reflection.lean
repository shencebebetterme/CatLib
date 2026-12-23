/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:30:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.RightAction

/-! # The two orientations of the trace pairing in Kong–Runkel (1.1) -/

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

section
variable [c : ComonObj A] (frob : IsFrobeniusAlgebraObject A)
local notation "t" => ComonObj.counit (X := A)
local notation "s" => ComonObj.comul (X := A)
include frob

theorem comul_right (sym : Symmetric p (toDual t)) :
    s ≫ toDual t ▷ A = rightAction p A := by
  let := reversePairing p A
  have eq : A ◁ toDual t ≫ ε_ D A = μ[A] ≫ t := by
    change A ◁ toDual t ≫ pivot p A ▷ D ≫ ε_ D E = _
    rw [whisker_exchange_assoc,← rightAdjointMate_comp_evaluation,← comp_whiskerRight_assoc]
    change (p.iso.hom.app A ≫ (toDual t)ᘁ) ▷ A ≫ ε_ A D = _
    rw [show p.iso.hom.app A ≫ (toDual t)ᘁ = _ from sym]
    exact toDual_evaluation (A := A) t
  apply (tensorLeftHomEquiv A D A A).symm.injective
  change _ = (tensorLeftHomEquiv A D A A).symm (tensorLeftHomEquiv A D A A μ[A])
  rw [Equiv.symm_apply_apply]
  change A ◁ (s ≫ toDual t ▷ A) ≫ (α_ A D A).inv ≫ ε_ D A ▷ A ≫ (λ_ A).hom = _
  rw [whiskerLeft_comp,Category.assoc,associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,eq,comp_whiskerRight,Category.assoc,
    ← reassoc_of% frob.1,ComonObj.counit_comul_assoc,Iso.inv_hom_id,Category.comp_id]

/-- In any symmetric Frobenius structure both traces are the counit
after multiplying the two outputs of the coproduct. -/
theorem reflection (sym : Symmetric p (toDual t)) :
    rightTrace p A = regularTrace p A := by
  rw [rightTrace,← comul_right p frob sym,Category.assoc,toDual_evaluation,trace_window p frob sym]

end

/-- The left loop of (1.1) and its mirror give identical functionals
whenever either trace pairing is perfect. -/
theorem right_eq (h : IsIso (toDual (rightTrace p A)) ∨ Nondegenerate p A) :
    rightTrace p A = regularTrace p A := by
  rcases h with h|h
  · let f := rightTrace p A
    let : IsIso (toDual f) := h
    let q : ExactPairing A A := exactPairingCongrRight (asIso (toDual f))
    have e : q.evaluation' = μ[A] ≫ f := toDual_evaluation _
    let := comonObj f e
    exact reflection p (isFrobenius f e) (right_symmetric p)
  let := canonical h
  exact reflection p (canonical_frobenius h) (trace_symmetric p)

theorem reflected_iff :
    IsIso (toDual (rightTrace p A)) ↔ Nondegenerate p A := by
  constructor
  · intro h
    unfold Nondegenerate
    rwa [← right_eq p (Or.inl h)]
  intro h
  rw [right_eq p (Or.inr h)]
  exact h

end CatLib.FrobeniusPairing
