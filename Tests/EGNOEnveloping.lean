/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:54:22 +08:00
-/
import CatLib.HopfAlgebra.Enveloping

/-! Checks for the enveloping Hopf algebra and its generating subspace. -/

noncomputable section
open UniversalEnvelopingAlgebra

variable (k L : Type*) [CommRing k] [LieRing L] [LieAlgebra k L]

example : HopfAlgebra k (UniversalEnvelopingAlgebra k L) := inferInstance
example : Coalgebra.IsCocomm k (UniversalEnvelopingAlgebra k L) := inferInstance

#check adjoin_range_ι
#check span_word_eq_top
#check ι_injective_of_injective
#check algHom_ext_ι
#check comul_ι
#check counit_ι
#check antipode_ι
#check isPrimitiveElem_ι

#print axioms UniversalEnvelopingAlgebra.instHopfAlgebra
#print axioms UniversalEnvelopingAlgebra.instIsCocomm
#print axioms adjoin_range_ι
#print axioms span_word_eq_top
#print axioms ι_injective_of_injective
#print axioms algHom_ext_ι
#print axioms comul_ι
#print axioms counit_ι
#print axioms antipode_ι
#print axioms isPrimitiveElem_ι
