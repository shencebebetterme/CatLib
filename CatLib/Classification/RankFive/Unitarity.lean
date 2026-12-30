/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:55:12 +08:00
-/
module

public import CatLib.Classification.RankFive.TensorCounts
public import CatLib.Classification.RankFive.Izumi.Unitary
public import CatLib.Classification.RankFive.LevelFourUnitary
public import CatLib.Classification.RankFive.RepS4.Unitary
public import CatLib.Classification.RankFive.NearGroupFour.UnitaryClasses
public import CatLib.Classification.SmallRankUnitary
public import CatLib.Classification.RankFive.LPR12
public import CatLib.Classification.RankFive.Lpr24.Classification

/-! # Pseudo-unitarity and unitarizability in rank five

A Perron fiber of size one gives an equivalence to the displayed unitary
model. The other rows are treated using the associator phase, unitary
equivariantization or explicit orthonormal trivalent bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory FusionTable GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

theorem unitary_of_pseudoUnitary {m : Model} (P : Realization ℂ (table_laws m))
    (p : IsPseudoUnitary P.C) : Nonempty (UnitaryModel P.C) := by
  cases m
  case tyC4 => exact TambaraYamagami.cyclicFourRow.unitary_of_table P
  case tyKlein => exact TambaraYamagami.kleinFourRow.unitary_of_table P
  case repD14 => exact CatLib.RepD14.Marking.unitary P.identification
  case repS4 => exact RepS4.unitaryModel P
  case su2Level4 => exact SlTwo.LevelFour.unitary_of_pseudoUnitary P p
  case lpr12 => exact LPR12.binary.unitaryModel LPR12.Hilbert.realization P
  case lpr24 => exact Lpr24.invariant.unitaryModel Lpr24.unitaryRealization P
  case izumiEquivariantization => exact Izumi.unitary_of_pseudoUnitary P p
  case nearGroupKlein => exact NearGroupFour.unitary_of_pseudoUnitary .klein P p
  case nearGroupC4 => exact NearGroupFour.unitary_of_pseudoUnitary .cyclic P p
  case vecC5 => exact LowRankPointed.Shape.unitary .cyclicFive P
  all_goals
    refine UnitaryRealization.of_perronCount_one (unitaryRealization _) ?_ P p
    exact (perronCount_eq _).trans (by decide)

end CatLib.RankFive
