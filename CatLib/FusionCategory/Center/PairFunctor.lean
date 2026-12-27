/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:08:22 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.DeligneEquivalence
public import CatLib.CategoryTheory.Monoidal.BraidedProduct
public import CatLib.FusionCategory.Center.NondegeneratePairs
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import CatLib.TensorCategory.Center.Factorization.Properties

/-! # The factorization functor into the Drinfeld center

The two sections associated to the braiding and its reverse give a bifunctor
on the underlying linear categories. Its monoidal comparison uses the reverse braiding
on the second input. See EGNO, Proposition 8.20.12.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.FusionCenter

/-- Multiply the positive central lift of the first input by the reverse lift of the second. -/
abbrev pairFunctor (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    C × C ⥤ Center C :=
  (Center.ofBraided C).prod (reverseBraided (A := C)) ⋙ tensor (Center C)

section Braiding
variable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Use the given braiding on the first factor and the reversed braiding on the second. -/
@[instance_reducible] def pairSourceBraiding : BraidedCategory (C × C) :=
  @productBraiding C C _ _ _ _ _ (reverseBraiding C)

attribute [local instance] pairSourceBraiding

/-- Product braiding identity for the canonical tensorator, as in R507. -/
theorem pairFunctor_braided (X Y : C × C) :
    Functor.LaxMonoidal.μ (pairFunctor C) X Y ≫ (pairFunctor C).map (β_ X Y).hom =
      (β_ ((pairFunctor C).obj X) ((pairFunctor C).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (pairFunctor C) Y X :=
  TensorCategory.Center.isProdBraided_ofBraided_ofReverseBraided X.1 Y.1 X.2 Y.2

/-- The tensorator of the factorization bifunctor intertwines the two specified braidings. -/
@[instance_reducible] def pairFunctorBraided : (pairFunctor C).Braided where
  toMonoidal := inferInstance
  braided := pairFunctor_braided C

end Braiding
end CatLib.FusionCenter
