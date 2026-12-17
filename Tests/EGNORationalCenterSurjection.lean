/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:39:52 +08:00
-/
import CatLib.FusionCategory.Center.RationalSurjection

open CategoryTheory MonoidalCategory CatLib CatLib.GrothendieckRing

example (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] :
    Function.Surjective ((centralForget (C := C)).toAddMonoidHom.toIntLinearMap.baseChange ℚ) :=
  rationalCentralForget_surjective k

#check BasedRingData.mul_centralAverage_one_injective
#check centralForget_of
#check centralForget_induction
#check rationalCentralForget_surjective
#print axioms BasedRingData.rational_center_surjective
#print axioms rationalCentralForget_surjective
