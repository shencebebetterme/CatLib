/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:08:17 +08:00
-/
import CatLib.HopfAlgebra.Functions.Classification

open CatLib
open scoped CatLib.FiniteFunctions

variable {k H G N : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [FiniteDimensional k H] [CharZero k] [IsAlgClosed k] [Group G] [Finite G] [Group N] [Finite N]

noncomputable example : Group (WithConv (H →ₐ[k] k)) := inferInstance
example : Finite (WithConv (H →ₐ[k] k)) := inferInstance
noncomputable example : H ≃ₐc[k] (WithConv (H →ₐ[k] k) → k) :=
  FiniteFunctions.classification k H

noncomputable example (e : H ≃ₐc[k] (G → k)) (f : H ≃ₐc[k] (N → k)) : G ≃* N :=
  FiniteFunctions.unique e f

#check FiniteFunctions.comul_apply
#check FiniteFunctions.counit_apply
#check FiniteFunctions.antipode_apply
#check FiniteFunctions.tangent_eq_zero
#check FiniteFunctions.card_characters
#check FiniteFunctions.classification
#check FiniteFunctions.classification_apply
#check FiniteFunctions.classification_antipode
#check FiniteFunctions.pointEquiv
#check FiniteFunctions.recover
#check FiniteFunctions.unique

#print axioms FiniteFunctions.bialgebra
#print axioms FiniteFunctions.hopfAlgebra
#print axioms FiniteFunctions.tangent_eq_zero
#print axioms FiniteFunctions.character_separates
#print axioms FiniteFunctions.card_characters
#print axioms FiniteFunctions.classification
#print axioms FiniteFunctions.classification_antipode
#print axioms FiniteFunctions.recover
#print axioms FiniteFunctions.unique
