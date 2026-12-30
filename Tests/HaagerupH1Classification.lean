/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:25:52 +08:00
-/
module

import CatLib.Classification.RankFour.HaagerupH1.Classification

/-! # Equivalence and existence for both Haagerup H₁ tensor forms -/

open CategoryTheory CatLib CatLib.FusionTable CatLib.RankFour CatLib.RankFour.HaagerupH1
local notation "L" => Model.haagerupH1.table_laws
universe u v u' v'

example (P : Realization.{u,v} ℂ L) (Q : Realization.{u',v'} ℂ L) :
    P.identification.BasedEquivalent Q.identification ↔
      TensorCategory.globalDim ℂ P.C = TensorCategory.globalDim ℂ Q.C :=
  (based_iff P Q).trans (same_dimension_iff P Q).symm

example (P : Realization.{u,v} ℂ L) (Q : Realization.{u',v'} ℂ L)
    (p : PivotalStructure P.C) (q : PivotalStructure Q.C) :
    PivotallyEquivalent ℂ p q ↔ loopScalar P = loopScalar Q :=
  (pivotal_parameter_iff P Q p q).trans
    ((parameter_eq_iff P Q).trans (loopScalar_eq_iff P Q).symm)

example (a : ℂ) (h : a^2 = a+3) :
    ∃ P : Realization.{u,v} ℂ L, loopScalar P = a ∧
      ∀ Q : Realization.{u,v} ℂ L, loopScalar Q = a →
        TensorCategory.IsTensorEquivalent ℂ Q.C P.C := by
  obtain ⟨P,e,w⟩ := (loop_classification.{u,v}.exists_unique_iff a).mp h
  exact ⟨P,e,fun Q f => (Realization.tensorSetoid_iff Q P).mp (w Q f)⟩

example {C : Type u} [Category.{v} C] [FusionCategory ℂ C] (h : Model.haagerupH1.Represents C) :
    ∃! p, TensorCategory.IsTensorEquivalent ℂ C (representative p).C :=
  unique_form h

example : Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ L)) = 2 := tensorCount

example : Nat.card (Realization.DimensionFiber.{u,v} L (Model.haagerupH1.table.globalFPDim : ℂ)) = 1 :=
  pseudoUnitary_count

#print axioms CatLib.TensorLink.Against.monoidal
#print axioms CatLib.Connection.monoidal_of_cells
#print axioms CatLib.RankFour.HaagerupH1.Cells.Normal.equal
#print axioms CatLib.RankFour.HaagerupH1.regular_frame
#print axioms CatLib.RankFour.HaagerupH1.loopScalar_eq_iff
#print axioms CatLib.RankFour.HaagerupH1.same_dimension_iff
#print axioms CatLib.RankFour.HaagerupH1.unique_form
#print axioms CatLib.RankFour.HaagerupH1.dimension_classification
#print axioms CatLib.RankFour.HaagerupH1.tensorCount
#print axioms CatLib.RankFour.HaagerupH1.pseudoUnitary_unique
