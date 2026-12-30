/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:55:14 +08:00
-/
module

import CatLib.Classification.RankFour.FibonacciTimesC2Unitary
import CatLib.Classification.RankFour.FibonacciSquareUnitary

/-! # Hilbert models, tensor classes and braided fibers in low rank -/

noncomputable section
open CategoryTheory CatLib CatLib.GradedHilbert CatLib.FusionTable
universe u v

example {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    (bound : Nat.card (SimpleClass C) ≤ 3) :
    Nonempty (UnitaryModel C) ↔ IsPseudoUnitary C :=
  unitary_iff_pseudoUnitary_of_rank_le_three bound

example : UnitaryRealization.unitaryTensorCount (RankOne.entry ()).laws = 1 :=
  (UnitaryRealization.unitaryTensorCount_eq _ RankOne.unitary_of_pseudoUnitary).trans
    RankOne.perronCount_unit

example : UnitaryRealization.unitaryTensorCount (RankTwo.table_laws 0) = 2 :=
  (UnitaryRealization.unitaryTensorCount_eq _ (RankTwo.unitary_of_pseudoUnitary 0)).trans
    RankTwo.perronCount_cyclic

example : UnitaryRealization.unitaryTensorCount (RankTwo.table_laws 1) = 1 :=
  (UnitaryRealization.unitaryTensorCount_eq _ (RankTwo.unitary_of_pseudoUnitary 1)).trans
    RankTwo.perronCount_fibonacci

example (m : RankThree.Model) :
    UnitaryRealization.unitaryTensorCount (RankThree.table_laws m) = RankThree.perronCounts m :=
  (UnitaryRealization.unitaryTensorCount_eq _ (RankThree.unitary_of_pseudoUnitary m)).trans
    (RankThree.perronCount_eq m)

example (P : Realization.{u,v} ℂ RankFour.Model.fibonacciTimesC2.table_laws) :
    Nonempty (UnitaryModel P.C) ↔ IsPseudoUnitary P.C :=
  UnitaryModel.iff_of_pseudoUnitary (RankFour.FibonacciTimesC2.unitary_of_pseudoUnitary P)

example (P : Realization.{u,v} ℂ RankFour.Model.kleinFour.table_laws) :
    Nonempty (UnitaryModel P.C) := LowRankPointed.Shape.unitary .kleinFour P

example (P : Realization.{u,v} ℂ RankFour.Model.cyclicFour.table_laws) :
    Nonempty (UnitaryModel P.C) := LowRankPointed.Shape.unitary .cyclicFour P

example (P : Realization.{u,v} ℂ (RankFive.table_laws .vecC5)) :
    Nonempty (UnitaryModel P.C) := LowRankPointed.Shape.unitary .cyclicFive P

example :
    BraidedRealization.pseudoUnitaryCount RankFour.Model.fibonacciSquared.table_laws = 3 :=
  Fibonacci.Square.pseudoUnitary_braided_count

#print axioms PointedFusionCategory.unitaryModel
#print axioms RepS3.Marking.unitary
#print axioms EvenE6.unitary_of_pseudoUnitary
#print axioms unitary_iff_pseudoUnitary_of_rank_le_three
#print axioms RankFour.FibonacciTimesC2.unitary_of_pseudoUnitary
#print axioms Fibonacci.Square.pseudoUnitary_braided_count
