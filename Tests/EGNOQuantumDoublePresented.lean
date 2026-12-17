/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:33:58 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.Presented
import CatLib.HopfAlgebra.QuantumDouble.Gamma

/-! EGNO 7.14.5–8 with the free-product quotient as the representation algebra. -/

noncomputable section
open CatLib CatLib.QuantumDouble CategoryTheory WithConv
open scoped TensorProduct RingTheory.LinearMap

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)

example : HopfAlgebra k (Presented k H) := inferInstance
example : Presented k H ≃ₐc[k] reconstructed k H := doubleEquiv k H
example : Module.finrank k (Presented k H) = Module.finrank k H ^ 2 := finrank_presented k H

example (a : H) (f : D) :
    ofDual k H f * ofAlgebra k H a = ordered k H (cross k H f a) :=
  cross_relation k H f a

example (a : H) (f : D) :
    multiplicationEquiv k H (a ⊗ₜ[k] f) =
      OrderedPresentation.left (cross k H) a * OrderedPresentation.right (cross k H) f :=
  multiplicationEquiv_tmul k H a f

attribute [local instance] dualCopHopfAlgebra
example : Ideal.IsHopfIdeal k (OrderedPresentation.ideal (cross k H)).asIdeal := isHopfIdeal k H

example : FiberEquivalent k (fiber k H) (FiniteModuleRep.forget k (Presented k H)) :=
  center_fiberEquivalent k H

#print axioms FiniteModuleRep.cofreeEquiv
#print axioms dualOperator_eq_gamma
#print axioms translateDual_eq_sum
#print axioms cross_relation_repr
#print axioms ordered_mul
#print axioms ofAlgebra_injective
#print axioms ofDual_injective
#print axioms testVector_bijective
#print axioms induced_ext
#print axioms ordered_bijective
#print axioms multiplicationEquiv_tmul
#print axioms finrank_presented
#print axioms isHopfIdeal_ker_of_surjective
#print axioms ker_freeAction
#print axioms isHopfIdeal
#print axioms doubleEquiv
#print axioms projection_apply
#print axioms center_fiberEquivalent
