/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:59:18 +08:00
-/
import CatLib.FusionCategory.MugerGaussSums
import CatLib.FusionCategory.Witt.ProductGaussSums
import CatLib.QuantumTopology.DeligneUniversal

/-! # Deligne and Müger products with no positivity assumption -/

open CategoryTheory CatLib CatLib.FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

section
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
    [Fintype (SimpleClass S.Category)] [Fintype (SimpleClass S.centralizer.Category)]
    (r : RibbonStructure C) (h : (S.restrictRibbon r).IsModular k)

example (n : ℤ) : integerGaussSumOver k r n =
    integerGaussSumOver k (S.restrictRibbon r) n *
      integerGaussSumOver k (S.centralizer.restrictRibbon r) n :=
  S.muger_integerGaussSum r h n

example : ribbonTwistLevelOver k r =
    Nat.lcm (ribbonTwistLevelOver k (S.restrictRibbon r))
      (ribbonTwistLevelOver k (S.centralizer.restrictRibbon r)) :=
  S.muger_twistLevel r h
end

section
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {X Y Z : Witt.Model k}
    [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)] [Fintype (SimpleClass Z.C)]
    (p : Witt.Product X Y Z) (r : RibbonStructure X.C) (s : RibbonStructure Y.C)

example : negativeGaussSum k (p.ribbon r s) = negativeGaussSum k r * negativeGaussSum k s :=
  (p.gaussSums_of_pair r s _ (p.ribbon_pair r s)).2

example : (∑ i : SimpleClass Z.C, ribbonSimpleDimensionOver k (p.ribbon r s) i ^ 2) =
    (∑ i : SimpleClass X.C, ribbonSimpleDimensionOver k r i ^ 2) *
      (∑ i : SimpleClass Y.C, ribbonSimpleDimensionOver k s i ^ 2) := by
  simpa only [integerGaussSumOver_zero] using p.ribbon_integerGaussSumOver r s 0
end

#print axioms QuantumTopology.deligne_iff_lift
#print axioms ClosedSimpleClasses.muger_integerGaussSum
#print axioms ClosedSimpleClasses.muger_twistLevel
#print axioms Witt.Product.ribbon_integerGaussSumOver
#print axioms Witt.Product.eq_ribbon_of_pair
