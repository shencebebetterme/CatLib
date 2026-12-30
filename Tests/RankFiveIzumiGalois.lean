/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:58:19 +08:00
-/
module

import CatLib.Classification.RankFive.Izumi.Galois
import CatLib.Classification.RankFive.Izumi.UnitaryForms

/-! # Reflected Galois models, quotient identification and the positive phases -/

open CategoryTheory CatLib CatLib.CyclicTwo CatLib.CategoricalGroupAction
open CatLib.RankFive CatLib.FusionTable CatLib.TensorCategory CatLib.GradedHilbert
local notation "P" => IzumiXu.Reflection.realization

example (σ : ℂ ≃+* ℂ) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D)
      (_ : CategoricalGroupAction Two D) (_ : TensorGroupAction ℂ Two D),
      IsTensorEquivalent ℂ D (IzumiXu.Galois.Space .six σ) ∧
      (∀ i : SimpleClass D, SimpleClass.mapEquivalence (act D flip) i = fusionDualClass ℂ i) ∧
      IsTensorEquivalent ℂ ((P).conjugate σ).C (EquivariantObject Two D) :=
  Izumi.conjugate_reduction σ

example (b : Bool) :
    Nonempty (UnitaryModel ((P).conjugate (IzumiXu.Galois.automorphism .six (b,false))).C) :=
  (Izumi.chosen_unitary_iff (P) IzumiXu.Reflection.unitaryModel.pseudoUnitary (b,false)).2 rfl

example (b : Bool) :
    ¬ IsPseudoUnitary ((P).conjugate (IzumiXu.Galois.automorphism .six (b,true))).C := by
  intro p
  have t := (Izumi.chosen_unitary_iff (P) IzumiXu.Reflection.unitaryModel.pseudoUnitary (b,true)).1
    (Izumi.unitary_of_pseudoUnitary _ p)
  contradiction

#print axioms CatLib.FusionChannels.Semilinear.map_smul
#print axioms CatLib.FusionMultiplicity.Rules.Galois.tensorIso_assoc
#print axioms CatLib.FusionMultiplicity.Rules.Recoupling.conjugate_equivalent
#print axioms CatLib.TensorGroupAction.conjugate
#print axioms CatLib.EquivariantObject.conjugate_equivalent
#print axioms CatLib.RankFive.Izumi.conjugate_reduction
#print axioms CatLib.RankFive.Izumi.chosen_unitary_iff
