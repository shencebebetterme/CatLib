/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:09:03 +08:00
-/
import CatLib.HopfAlgebra.EnvelopingInjection

/-! Regression tests for EGNO 5.10.1. -/

open Bialgebra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w

section
variable (k : Type u) (H : Type v) [CommRing k] [Ring H] [Bialgebra k H]

example (x : primitiveLieSubalgebra k H) :
    primitiveEnvelopingMap k H (ι k x) = x.val :=
  primitiveEnvelopingMap_ι k H x

example : (primitiveEnvelopingMap k H).toAlgHom.range =
    Algebra.adjoin k {x : H | IsPrimitiveElem k x} :=
  primitiveEnvelopingMap_range k H

end

section
variable (k : Type u) [Field k] [CharZero k] {H : Type v} [Ring H] [Bialgebra k H]
    {L : Type w} [LieRing L] [LieAlgebra k L]

example (f : L →ₗ⁅k⁆ H) (hf : Function.Injective f) (hp : ∀ x, IsPrimitiveElem k (f x)) :
    Function.Injective (liftPrimitive k f hp) :=
  lift_injective_of_isPrimitiveElem k f hf hp

example : Function.Injective (primitiveEnvelopingMap k H) :=
  primitiveEnvelopingMap_injective k H

end

#print axioms CatLib.Primitive.reducedComul_mem_words
#print axioms CatLib.Primitive.injective_of_primitive_generated
#print axioms UniversalEnvelopingAlgebra.liftPrimitive
#print axioms UniversalEnvelopingAlgebra.liftPrimitive_ι
#print axioms UniversalEnvelopingAlgebra.lift_range_eq_adjoin
#print axioms UniversalEnvelopingAlgebra.lift_injective_of_isPrimitiveElem
#print axioms Bialgebra.primitiveLieSubalgebra
#print axioms Bialgebra.primitiveEnvelopingMap
#print axioms Bialgebra.primitiveEnvelopingMap_ι
#print axioms Bialgebra.primitiveEnvelopingMap_range
#print axioms Bialgebra.primitiveEnvelopingMap_injective
