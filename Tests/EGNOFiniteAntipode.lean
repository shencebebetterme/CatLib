/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:37:08 +08:00
-/
import CatLib.HopfAlgebra.FiniteAntipode
import CatLib.HopfAlgebra.Quantum.QuantumGroup

open CatLib HopfAlgebra
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

example (B : Type*) [Ring B] [Algebra k B] (f g : H →ₐ[k] B)
    (h : ∀ a, f (antipode k (antipode k a)) = g (antipode k (antipode k a))) : f = g :=
  algHom_ext_of_antipode_pow 2 f g h

variable [FiniteDimensional k H]

example : Function.Bijective (antipode k (A := H)) := finite_antipode_bijective k H
example : finiteAntipodeStatement k H := finite_antipode_bijective k H

#print axioms algHom_ext_of_antipode
#print axioms algHom_ext_of_antipode_pow
#print axioms rangeProjection
#print axioms antipodeEvenPower
#print axioms finite_antipode_bijective
