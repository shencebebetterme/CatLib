/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:26:40 +08:00
-/
import CatLib.Models.VerlindeTwo.TiltingMonoidal

/-! Regression tests for comparison with the tensor powers of the fundamental module. -/

open CategoryTheory CatLib CatLib.QuantumSL2 CatLib.VerlindeTwo
noncomputable section
variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8)

example : (tiltingEquivalence hq).functor.Linear k := inferInstance
example : (tiltingEquivalence hq).inverse.Linear k := inferInstance
example : (tiltingEquivalence hq).IsMonoidal := inferInstance

example {X Y : Summand hq} (f : X ⟶ Y) :
    ((tiltingEquivalence hq).functor.map f).val = f.val := rfl

example (a : Weight) :
    (tiltingEquivalence hq).functor.obj (Summand.alcove hq a) ≅
      Weyl.tilting (levelTwoRoot hq) (highest a) (by have := highest_le_two a; omega) :=
  tiltingGeneratorIso hq a

example : (tiltingQuotientEquivalence hq).functor.Linear k := inferInstance
example : (tiltingQuotientEquivalence hq).inverse.Linear k := inferInstance

example {X Y : Summand hq} (f : X ⟶ Y) :
    (tiltingQuotientEquivalence hq).functor.map ((Summand.project hq).map f) =
      (Tilting.project (parameter hq)).map ((tiltingEquivalence hq).functor.map f) := rfl

example (a : Weight) :
    (tiltingQuotientEquivalence hq).functor.obj
      ((Summand.project hq).obj (Summand.alcove hq a)) ≅
        Weyl.image (levelTwoRoot hq) (highest a) (by have := highest_le_two a; omega) :=
  quotientGeneratorIso hq a

variable [CharZero k]

example (a : Weight) :
    (tiltingQuotientEquivalence hq).functor.obj (Summand.V hq a) ≅
      Weyl.simpleObject (levelTwoRoot hq) (highestEquiv a) :=
  tiltingSimpleIso hq a

local instance : TensorStable (Tilting.qtrace (parameter hq)).relation :=
  Weyl.tensorStable (levelTwoRoot hq)

example : (tiltingQuotientEquivalence hq).functor.Monoidal := inferInstance
example : (tiltingQuotientEquivalence hq).inverse.Monoidal := inferInstance
example : (tiltingQuotientEquivalence hq).IsMonoidal := inferInstance
example : NatTrans.IsMonoidal (inverseProjectionIso hq).hom := inferInstance
example : NatTrans.IsMonoidal (projectionIso hq).hom := inferInstance

#print axioms tiltingEquivalence
#print axioms tiltingGeneratorIso
#print axioms tiltingQuotientEquivalence
#print axioms quotientGeneratorIso
#print axioms project_tilting
#print axioms tiltingSimpleIso
#print axioms quotientComparisonMonoidal
#print axioms quotientComparisonIsMonoidal
#print axioms projectionIso_isMonoidal
