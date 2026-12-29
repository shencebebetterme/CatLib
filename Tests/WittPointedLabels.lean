/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:44:39 +08:00
-/
import CatLib.FusionCategory.Witt.PointedLabelClasses

/-! # Witt comparison for all small pointed modular categories -/

noncomputable section
open CatLib CatLib.LowRankPointed CatLib.Witt CatLib.WZW.Generation
open CatLib.Signature.Pointed
local notation "J" => classOf Ising.model

example (P Q : Modular) :
    classOf P.wittModel = classOf Q.wittModel ↔
      P.row.label.wittRow = Q.row.label.wittRow :=
  Modular.witt_classified.equiv_iff _ _

example :
    classOf (Label.wittModel ⟨.kleinFour,0⟩) = classOf (Label.wittModel ⟨.kleinFour,3⟩) ∧
      ¬ Nonempty (LinearBraidedEquivalence ℂ (Label.Model ⟨.kleinFour,0⟩)
        (Label.Model ⟨.kleinFour,3⟩)) := by
  rw [Label.witt_eq_iff,Label.braided_iff_eq]
  decide +kernel

example : classOf (Label.wittModel ⟨.kleinFour,1⟩) = 8 • (J) :=
  Label.four_class (a:=⟨.kleinFour,1⟩) rfl

example : classOf (Label.wittModel ⟨.cyclicFour,2⟩) = 10 • (J) :=
  Label.four_class (a:=⟨.cyclicFour,2⟩) rfl

example : classOf (Label.wittModel ⟨.cyclicTwo,0⟩) +
    classOf (Label.wittModel ⟨.cyclicTwo,1⟩) = 0 := by
  change (Label.witt ⟨.cyclicTwo,0⟩).val + (Label.witt ⟨.cyclicTwo,1⟩).val = 0
  rw [Label.semion,Label.reverse_semion]
  simp

example : classOf (Label.wittModel ⟨.cyclicThree,1⟩) =
    -(primeLine ⟨3,Nat.prime_three⟩).val := Label.cyclicThree_one

example : classOf (Label.wittModel ⟨.cyclicFive,0⟩) =
    (primeLine ⟨5,by decide⟩).val + (primary ⟨5,by decide⟩).val :=
  congrArg Subtype.val Label.cyclicFive_zero

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    Nat.card {x : WittGroup k // Presents x 4} = 8 := (witt_counts k).2.2.1

#print axioms CatLib.Signature.Pointed.Presents.pow_eq_iff
#print axioms CatLib.Signature.Pointed.metric_phase
#print axioms CatLib.LowRankPointed.Label.four_class
#print axioms CatLib.LowRankPointed.Label.witt_eq_cases
#print axioms CatLib.LowRankPointed.Modular.witt_classified
#print axioms CatLib.LowRankPointed.card_witt_classes
#print axioms CatLib.LowRankPointed.witt_counts
