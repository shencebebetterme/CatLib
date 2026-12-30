/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:34:24 +08:00
-/
module

import CatLib.Classification.RankFour.HaagerupH1.Unitary

/-! # Unitary equivalence and the two roots of the Haagerup quadratic -/

open CategoryTheory CatLib CatLib.FusionTable CatLib.RankFour
open DaggerCategory CatLib.RankFour.HaagerupH1
local notation "L" => Model.haagerupH1.table_laws
universe u v u' v'

example (P : UnitaryRealization.{u,v} L) (Q : UnitaryRealization.{u',v'} L) :
    ∃ (F : P.C ⥤ Q.C) (_ : F.Monoidal), TensorCategory.IsUnitaryMonoidalEquivalence F ∧
      ∀ i, ∃ r : F.obj (P.labels i).rep ≅ (Q.labels i).rep, dagger r.hom = r.inv :=
  unitary_equivalence P Q

example : UnitaryRealization.unitaryTensorCount L = 1 := unitary_count.{1,0}

example {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    (h : Model.haagerupH1.Represents C) :
    Nonempty (GradedHilbert.UnitaryModel C) ↔ IsPseudoUnitary C :=
  unitarizable_iff h

example (P : Realization.{u,v} ℂ L) :
    Nonempty (GradedHilbert.UnitaryModel P.C) ↔
      P.identification.BasedEquivalent Haagerup.h1Unitary.identification :=
  (unitaryModel_iff P).trans (based_iff_pseudoUnitary P _).symm

example : ¬ Nonempty (GradedHilbert.UnitaryModel otherForm.C) :=
  fun t => other_not_pseudoUnitary ((unitaryModel_iff _).mp t)

#print axioms CatLib.FusionTable.UnitaryRealization.unitary_of_based
#print axioms CatLib.RankFour.HaagerupH1.unitaryModel_iff
#print axioms CatLib.RankFour.HaagerupH1.unitary_count
#print axioms CatLib.RankFour.HaagerupH1.unitary_loop_iff
#print axioms CatLib.RankFour.HaagerupH1.unitary_equivalence
#print axioms CatLib.RankFour.HaagerupH1.other_loop
#print axioms CatLib.RankFour.HaagerupH1.other_not_unitary
#print axioms CatLib.RankFour.HaagerupH1.based_other_iff
