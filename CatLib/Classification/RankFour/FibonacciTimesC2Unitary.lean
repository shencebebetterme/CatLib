/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:53:03 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciTimesC2Classes
public import CatLib.Classification.SmallRankUnitary
public import CatLib.FusionCategory.Dimension.PseudoUnitarySubcategory
public import CatLib.FusionCategory.Unitarity.DeligneHilbert

/-! # Unitary tensor classes of Fibonacci times C₂

The two factors are full fusion subcategories. Restricting
pseudo-unitarity to them and taking their unitary Deligne product
produces Hilbert models for both pointed associators.
-/

@[expose] public section
namespace CatLib.RankFour.FibonacciTimesC2
open CategoryTheory DeligneTensorProduct FusionTable GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

theorem unitary_of_pseudoUnitary (P : Realization ℂ Model.fibonacciTimesC2.table_laws)
    (p : IsPseudoUnitary P.C) : Nonempty (UnitaryModel P.C) := by
  let M := Realization.resize.{1,0} P
  let e := Realization.resize_equivalent.{1,0} P
  have pu : IsPseudoUnitary M.C := e.pseudoUnitary_iff.mpr p
  let := Fintype.ofEquiv _ M.labels
  apply e.unitaryModel
  apply ((Realization.tensorSetoid_iff _ _).mp (tensor_cover M)).unitaryModel
  have q (a : Fin 2) : IsPseudoUnitary (tensorFactor M a).C :=
    ((numbering M).factor a).pseudoUnitary pu
  exact UnitaryModel.deligneProduct
    (RankTwo.unitary_of_pseudoUnitary 1 (tensorFactor M 1) (q 1))
    (RankTwo.unitary_of_pseudoUnitary 0 (tensorFactor M 0) (q 0))

end CatLib.RankFour.FibonacciTimesC2
