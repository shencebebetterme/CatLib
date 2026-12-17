/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:12:39 +08:00
-/
import CatLib.TwoCategory.Gray.Coherent

/-! Regression checks for Eckmann–Hilton and the one-object delooping. -/

open CategoryTheory CatLib.TwoCategory.Gray

section

open Bicategory

variable {B : Type*} [Bicategory B] {I : B} (T : UnitTensor B I)

/-- Yang–Baxter for the actual 2-cells supplied by the tensor pseudofunctor. -/
example (X Y Z : I ⟶ I) :
    (α_ X Y Z).inv ≫ (T.crossing X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (T.crossing X Z).hom ≫ (α_ Y Z X).inv ≫
        (T.crossing Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      X ◁ (T.crossing Y Z).hom ≫ (α_ X Z Y).inv ≫ (T.crossing X Z).hom ▷ Y ≫
        (α_ Z X Y).hom ≫ Z ◁ (T.crossing X Y).hom := by
  let := T.braided
  exact BraidedCategory.yang_baxter (C := EndMonoidal I) X Y Z

end

section

open MonoidalCategory

variable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The middle interchange uses the input braiding in the positive direction. -/
example (X Y Z W : C) :
    ((Braided.unitTensor C).tensor.mapComp
      (a := (MonoidalSingleObj.star C, MonoidalSingleObj.star C))
      (b := (MonoidalSingleObj.star C, MonoidalSingleObj.star C))
      (c := (MonoidalSingleObj.star C, MonoidalSingleObj.star C))
      (X,Y) (Z,W)).inv = tensorμ X Y Z W := rfl

/-- No symmetry hypothesis is needed to recover the original overcrossing. -/
example (X Y : C) : ((Braided.unitTensor C).crossing X Y).hom = (β_ X Y).hom := by
  rw [Braided.crossing_eq]

example (X Y Z : C) : (Braided.coherent C).assoc X Y Z = α_ X Y Z := rfl

end

#print axioms onEnd_μ
#print axioms interchange_product
#print axioms interchange_tests
#print axioms Unital.braided
#print axioms UnitTensor.braided
#print axioms deloop
#print axioms Delooping.unitTensor
#print axioms Braided.unitTensor
#print axioms Braided.coherent
#print axioms Braided.crossing_eq
#print axioms Braided.comparisonBraided
