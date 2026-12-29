/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:11:50 +08:00
-/
module

import CatLib.Classification.RankFour.SPrimeClasses

/-! # S′ model realization, classification and recovery of the markings -/

open CategoryTheory CatLib CatLib.RankFour.SPrime CatLib.FusionTable CatLib.TensorCategory
set_option backward.isDefEq.respectTransparency false

example : Nat.card (Quotient (Realization.tensorSetoid.{1,0,0} ℂ laws)) = 4 :=
  tensor_count

example {z : ℂ} (hz : z ^ 4 = -1) :
    ∃! q, (tensor_classes.classesEquiv q).val = z :=
  (tensor_classes.existsUnique_class_iff z).mp (primitive_iff.mpr hz)

example : IsPrimitiveRoot (value standard) 8 := tensor_classes.allowed standard

example (z : Phase) : categoryTable ℂ (model z).labels = RankFour.Model.evenPartSPrime.table :=
  (model z).table_eq

example (z w : Phase) :
    IsTensorEquivalent ℂ (TensorModel z) (TensorModel w) ↔ z = w :=
  tensor_models_iff z w

example (P : Realization ℂ laws) :
    ∃! z : Phase, IsTensorEquivalent ℂ P.C (TensorModel z) :=
  existsUnique_model P.labels P.table_eq

example {C : Type*} [Category* C] [FusionCategory ℂ C]
    (P Q : Categorification laws.basedRingData ℂ C) : P.BasedEquivalent Q :=
  (based_iff P Q).mpr ((tensor_iff P.indices (laws.marking_table P)
    P.indices (laws.marking_table P)).mpr rfl)

#print axioms CatLib.RankFour.SPrime.Symbols.coherent
#print axioms CatLib.RankFour.SPrime.TensorModel.fusion
#print axioms CatLib.RankFour.SPrime.Admissible.normalForm
#print axioms CatLib.RankFour.SPrime.tensor_iff
#print axioms CatLib.RankFour.SPrime.based_iff
#print axioms CatLib.RankFour.SPrime.tensor_count
