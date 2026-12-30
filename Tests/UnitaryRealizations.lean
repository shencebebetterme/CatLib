/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:03:33 +08:00
-/
import CatLib.Models.IzumiXu.Unitary
import CatLib.Models.RankFive.LPR12Unitary
import CatLib.Models.RankFour.SPrime.Unitary
import CatLib.Models.RankThree.UnitaryRealizations
import CatLib.Models.SlTwo.UnitaryCatalog
import CatLib.Models.TambaraYamagami.CatalogBraidings
import CatLib.Models.TambaraYamagami.CyclicParameters
import CatLib.Models.TambaraYamagami.Unitary
import CatLib.TensorCategory.Condensation.CoisometricAction

/-! # Marked unitary categories and the coisometric multiplication test -/

open CatLib CategoryTheory MonoidalCategory MonObj FusionTable
noncomputable section

example (a : RankThree.Model) : UnitaryRealization.{1,0} (RankThree.table_laws a) :=
  (RankThree.unitaryRealization a).marked

example : UnitaryRealization.{1,0} RankFour.Model.evenPartSPrime.table_laws :=
  RankFour.SPrime.unitaryRealization

example : UFC SlTwo.levelEightEvenUnitary.C := inferInstance

example : UnitaryRealization.{1,0} (RankFive.table_laws .lpr12) :=
  RankFive.LPR12.Hilbert.realization

example : UnitaryRealization.{1,0} (RankFive.table_laws .tyC4) :=
  TambaraYamagami.cyclicFourRow.unitary (TambaraYamagami.Cyclic.data (1,1))

example (s : IzumiXu.Branch) : UFC (IzumiXu.unitaryModel s).Category := inferInstance

example {C : Type*} [Category* C] [UFC C] (A : C) [MonObj A] :
    IsNormalizedQSystem A ↔ IsCoisometry μ[A] :=
  normalizedQSystem_iff

#print axioms CatLib.normalizedQSystem_iff
#print axioms CatLib.RankFour.SPrime.unitaryRealization
#print axioms CatLib.SlTwo.levelEightEvenUnitary
