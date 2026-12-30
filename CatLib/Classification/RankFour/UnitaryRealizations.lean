/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:37:35 +08:00
-/
module

public import CatLib.Classification.GroupUnitary
public import CatLib.Models.SlTwo.UnitaryCatalog
public import CatLib.Models.RankFour.FibonacciProductUnitary
public import CatLib.Models.RankFour.SPrime.Unitary
public import CatLib.Models.RankFour.AdjointE8.Unitary
public import CatLib.Models.TwoDTwo.Unitary
public import CatLib.Models.Haagerup.Unitary
public import CatLib.Models.TambaraYamagami.CyclicClasses
public import CatLib.Models.TambaraYamagami.Unitary
public import CatLib.Models.IzumiXu.Catalog

/-! # Marked unitary realizations of all rank-four rules -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Each row is realized in a C*-category with unitary associator
and unit constraints. The identification remembers the order of all four labels. -/
def Model.unitaryRealization : (m : Model) → UnitaryRealization.{1,0} m.table_laws
  | .kleinFour => kleinFour_unitary
  | .fibonacciTimesC2 => SlTwo.levelThreeUnitary
  | .repD10 => repD10_unitary
  | .adjointSU2Level6 => SlTwo.levelSixEvenUnitary
  | .fibonacciSquared =>
    UnitaryRealization.ofTableEquivalence (C := FibonacciProduct.unitaryModel.Category)
      _ FibonacciProduct.indices FibonacciProduct.table FibonacciProduct.unitaryModel.tensorEquivalence
  | .adjointSU2Level7 => SlTwo.levelSevenEvenUnitary
  | .cyclicFour => cyclicFour_unitary
  | .tambaraYamagamiC3 =>
    TambaraYamagami.cyclicThreeRow.unitary (TambaraYamagami.Cyclic.data (1,1))
  | .evenPartSPrime => SPrime.unitaryRealization
  | .evenPart2D2 => Model.evenPart2D2.table_laws.unitaryRealization
      TwoDTwo.realization.identification TwoDTwo.unitaryModel
  | .haagerupH1 => Haagerup.h1Unitary
  | .repA4 => repA4_unitary
  | .adjointE8 => AdjointE8.unitaryRealization
  | .nearGroupC3Three => Model.nearGroupC3Three.table_laws.unitaryRealization
      (IzumiXu.realization .three).identification (IzumiXu.unitaryModel .three)
  | .nearGroupC3Six => Model.nearGroupC3Six.table_laws.unitaryRealization
      (IzumiXu.realization .six).identification (IzumiXu.unitaryModel .six)

end CatLib.RankFour
