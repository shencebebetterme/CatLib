/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:37:48 +08:00
-/
module

public import CatLib.Classification.GroupUnitary
public import CatLib.Classification.RankFive.Modular.AdjointUnitarity
public import CatLib.Models.TambaraYamagami.CyclicClasses
public import CatLib.Models.TambaraYamagami.Unitary
public import CatLib.Models.SlTwo.UnitaryCatalog
public import CatLib.Models.RankFive.LPR12Unitary
public import CatLib.Models.RankFive.Lpr24.Unitary
public import CatLib.Models.IzumiXu.UnitaryEquivariantization
public import CatLib.Models.NearGroupFour.Realization

/-! # Marked unitary realizations of all rank-five rules -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The seven group rows use the same order of irreducibles as
their symmetric representation models. -/
def unitaryRealization : (m : Model) → UnitaryRealization.{1,0} (table_laws m)
  | .vecC5 => IntegralRule.unitary .vecC5
  | .tyC4 => TambaraYamagami.cyclicFourRow.unitary (TambaraYamagami.Cyclic.data (1,1))
  | .tyKlein => IntegralRule.unitary .tyKlein
  | .su2Level4 => SlTwo.levelFourUnitary
  | .repD14 => IntegralRule.unitary .repD14
  | .repS4 => IntegralRule.unitary .repS4
  | .adjointSU2Level8 => SlTwo.levelEightEvenUnitary
  | .adjointSU2Level9 => SlTwo.levelNineEvenUnitary
  | .lpr12 => LPR12.Hilbert.realization
  | .lpr24 => Lpr24.unitaryRealization
  | .repA5 => IntegralRule.unitary .repA5
  | .repFrobenius21 => IntegralRule.unitary .repFrobenius21
  | .adjointSU3Level4 => AdjointThreeFour.unitaryRealization
  | .repAffine20 => IntegralRule.unitary .repAffine20
  | .izumiEquivariantization => IzumiXu.Reflection.unitaryRealization
  | .nearGroupKlein => NearGroupFour.unitaryRealization .klein
  | .nearGroupC4 => NearGroupFour.unitaryRealization .cyclic

end CatLib.RankFive
