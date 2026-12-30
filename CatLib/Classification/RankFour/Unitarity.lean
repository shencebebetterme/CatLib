/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:55:45 +08:00
-/
module

public import CatLib.Classification.RankFour.UnitaryPairs
public import CatLib.Classification.RankFour.TwoDTwo.Classification
public import CatLib.Classification.RankFour.FibonacciTimesC2Unitary
public import CatLib.Classification.RankFour.RepA4.Unitary
public import CatLib.Classification.RankFour.IzumiXu.Unitary
public import CatLib.Classification.RankFour.HaagerupH1.Unitary
public import CatLib.Classification.SmallRankUnitary

/-! # Pseudo-unitarity and unitarizability in rank four -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionTable GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem unitary_of_pseudoUnitary
    {m : Model} (P : Realization ℂ m.table_laws) (p : IsPseudoUnitary P.C) :
    Nonempty (UnitaryModel P.C) := by
  cases m
  case cyclicFour => exact LowRankPointed.Shape.unitary .cyclicFour P
  case kleinFour => exact LowRankPointed.Shape.unitary .kleinFour P
  case fibonacciTimesC2 => exact FibonacciTimesC2.unitary_of_pseudoUnitary P p
  case repD10 => exact CatLib.RepD10.Marking.unitary P.identification
  case tambaraYamagamiC3 => exact TambaraYamagami.cyclicThreeRow.unitary_of_table P
  case repA4 => exact RepA4.unitaryModel P
  case adjointE8 => exact Model.unitary_of_pair (.inr rfl) P p
  case evenPartSPrime => exact Model.unitary_of_pair (.inl rfl) P p
  case haagerupH1 => exact HaagerupH1.unitary_of_pseudoUnitary P p
  case nearGroupC3Three => exact IzumiXu.Classification.unitary_of_pseudoUnitary .three P p
  case nearGroupC3Six => exact IzumiXu.Classification.unitary_of_pseudoUnitary .six P p
  case evenPart2D2 => exact Model.evenPart2D2.unitaryRealization.of_perronCount_one TwoDTwo.pseudoUnitary_count P p
  all_goals
    refine UnitaryRealization.of_perronCount_one (Model.unitaryRealization _) ?_ P p
    exact (perronCount_eq _).trans (by decide)

end CatLib.RankFour
