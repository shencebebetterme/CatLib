/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:03:33 +08:00
-/
import CatLib.FusionCategory.Grothendieck.UnitaryRecognition
import CatLib.Models.Haagerup.Unitary
import CatLib.Models.RankFour.AdjointE8.Unitary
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

example (P : UnitaryRealization RankFour.Model.adjointE8.table_laws) :
    TensorCategory.IsTensorEquivalent ℂ (UnitaryRealization.resize.{0,0} P).C P.C :=
  P.resize_equivalent

example : UFC RankFour.AdjointE8.unitaryRealization.C := inferInstance
example : UFC Haagerup.h1Unitary.C := inferInstance

#print axioms CatLib.QuantumSchur.exists_normalized
#print axioms CatLib.RankFour.AdjointE8.unitary_labels
#print axioms CatLib.FusionTable.UnitaryRealization.perronEquiv
#print axioms CatLib.FusionTable.UnitaryRealization.forget_injective
