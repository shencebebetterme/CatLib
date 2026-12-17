/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:58:03 +08:00
-/
import CatLib.TensorCategory.CoendReconstruction.Classification
import CatLib.TensorCategory.CoendReconstruction.DualFiberPair

open CategoryTheory CatLib

universe u
variable (k : Type u) [Field k]

example (P : RingFiberPair k) :
    RingFiberPair.classification k ⟦P⟧ = Quotient.mk _ P.coendBialgebra := rfl

example (P Q : RingFiberPair k) :
    RingFiberPair.classification k ⟦P⟧ = RingFiberPair.classification k ⟦Q⟧ ↔
      FiberEquivalent k P.F Q.F :=
  (RingFiberPair.classification k).injective.eq_iff.trans Quotient.eq

example (H : BialgCat.{u} k) :
    (RingFiberPair.classification k).symm (Quotient.mk _ H) = ⟦RingFiberPair.comodules H⟧ := rfl

example (P : RigidFiberPair k) : IsTensorCategory k P.C := inferInstance
example (P : RigidFiberPair k) : HasBijectiveAntipode k P.coendHopf.val := P.coendHopf.property

#print axioms MatrixCoefficient.fiberEquivalent_iff
#print axioms RingFiberPair.comodules_congr
#print axioms RingFiberPair.comodules_coendBialgebra
#print axioms RingFiberPair.classification
#print axioms LeftDualFiberPair.coendHopf_congr
#print axioms RigidFiberPair.coendHopf_congr
