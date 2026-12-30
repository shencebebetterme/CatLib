/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:45:13 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidedRecognition
public import CatLib.FusionCategory.FusionMultiplicity.RibbonLabels
public import CatLib.Modular.MarkingTransport

/-! # From labelled ribbon data to numerical symbols and back

The vacuum row prescribes the dimensions, and the degree labels of
the graded model fix the full marking. The comparison includes singular
matrices. Invertibility will enter only in the modularity test.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory
universe z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] (N : Rules I M) (S : Matrix I I k) (θ : I → kˣ)

/-- Balancing computed with the number of allowed slots on each channel. -/
def Balances : Prop :=
  ∀ i j, (θ i : k) * (θ j : k) * S i j =
    ∑ l, (Fintype.card (N.Slot i j l) : k) * (θ l : k) * S N.unit l

/-- Numerical conditions on an associator and the crossings. The
dimension and monodromy equations are tested on the same symbols. -/
def HasRibbonSymbols (dual : I → I) (θ : I → kˣ) (d : I → k) : Prop :=
  ∃ P : N.RigidForm k, P.dual = dual ∧ ∃ B : BraidingSymbols P.data,
    B.HasMonodromy θ ∧ P.HasDimensions B θ d

variable {S θ}

/-- Read the numerical conditions from any realization with the given
multiplicities. Conjugating the braiding preserves the labels. -/
theorem symbols_of_matrices [IsAlgClosed k] {C : Type*} [Category.{z} C]
    [FusionCategory k C] [BraidedCategory C] {e : I ≃ SimpleClass C}
    (h : RibbonMatrixConditions e N.unit S θ)
    (hmul : ∀ i j l, fusionMultiplicity k (e i).rep (e j).rep (e l).rep =
      Fintype.card (N.Slot i j l))
    (dual : I → I) (inv : Function.Involutive dual)
    (vac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot)) :
    (∀ i, θ (dual i) = θ i) ∧ N.Balances S θ ∧ N.HasRibbonSymbols dual θ (S N.unit) := by
  obtain ⟨P,B,hp,F,labels⟩ := N.exists_braided_recoupling e (split_of_isAlgClosed C k)
    hmul dual inv vac
  let := P.rigid
  let := P.fusion
  let b := P.data.braidingEquiv.symm B
  have m := h.transport F.equiv
  rw [labels] at m
  obtain ⟨hd,hm⟩ := (P.channels_iff b B B.hasBraidingMatrices θ).mp m.channels
  rw [hp] at hd
  refine ⟨hd, ?_, P,hp,B,hm,(P.closure_iff b B B.hasBraidingMatrices θ _).mp m.dimensions⟩
  intro i j
  simpa only [hmul] using h.balancing i j

variable {N}

/-- The reconstructed braiding and homogeneous lines recover all of
the prescribed matrix conditions. -/
theorem RigidForm.matrices (P : N.RigidForm k) (B : BraidingSymbols P.data)
    (hd : ∀ i, θ (P.dual i) = θ i) (bal : N.Balances S θ)
    (mon : B.HasMonodromy θ) (dim : P.HasDimensions B θ (S N.unit)) :
    letI := P.fusion
    letI := P.data.braidingEquiv.symm B
    RibbonMatrixConditions (C := P.Space) (GradedVec.simpleClassEquiv k) N.unit S θ := by
  let := P.fusion
  let b := P.data.braidingEquiv.symm B
  refine ⟨P.unit_eq.symm, (P.channels_iff b B B.hasBraidingMatrices θ).mpr ⟨hd,mon⟩,
    (P.closure_iff b B B.hasBraidingMatrices θ _).mpr dim, ?_⟩
  intro i j
  refine (bal i j).trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [← P.data.categoryRule_simpleClassEquiv i j l]

end CatLib.FusionMultiplicity.Rules
