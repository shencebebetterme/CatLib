/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:23:41 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Recognition
public import CatLib.Classification.ModelClasses

/-! # The unmarked tensor classes of either C₃ near-group rule -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

open FusionTable TensorCategory Galois

abbrev representative (b : Bool × Bool) := Galois.realization s (automorphism s b)

theorem tensor_realization (P : Realization.{1,0} ℂ (row s).table_laws) :
    ∃! b : Bool × Bool, (tensorRel s).r (representative s b) P := by
  simp only [Realization.tensorSetoid_iff]
  exact exists_unique s P.labels P.table_eq

/-- The four previously constructed inequivalent classes exhaust the
tensor quotient, forgetting the based-ring identification. -/
theorem tensor_classified :
    ClassifiedBy (tensorRel s) (fun P => (tensor_realization s P).choose) (fun _ => True) :=
  ClassifiedBy.ofModels (representative s) (tensor_realization s)

def tensorClasses : Quotient (tensorRel s) ≃ Bool × Bool :=
  (tensor_classified s).labelsEquiv

@[simp] theorem tensorClasses_four (b : Bool × Bool) :
    tensorClasses s (four s b) = b :=
  ((tensor_realization s (representative s b)).choose_spec.2 b ((tensorRel s).refl _)).symm

theorem four_bijective : Function.Bijective (four s) := by
  refine ⟨(four s).injective,fun x => ⟨tensorClasses s x,?_⟩⟩
  exact (tensorClasses s).injective (tensorClasses_four s _)

theorem tensor_card : Nat.card (Quotient (tensorRel s)) = 4 := by
  rw [Nat.card_congr (tensorClasses s)]
  simp

end CatLib.IzumiXu.Classification
