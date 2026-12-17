/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:02:13 +08:00
-/
import CatLib.TensorCategory.CoendReconstruction.HopfClassification

open CategoryTheory CatLib
universe u
variable (k : Type u) [Field k]

example (P : LeftDualFiberPair k) :
    LeftDualFiberPair.classification k ⟦P⟧ = Quotient.mk _ P.coendHopf := rfl

example (H : HopfAlgCat.{u} k) :
    (LeftDualFiberPair.classification k).symm (Quotient.mk _ H) =
      ⟦LeftDualFiberPair.comodules H⟧ := rfl

example (P : RigidFiberPair k) :
    RigidFiberPair.classification k ⟦P⟧ = Quotient.mk _ P.coendHopf := rfl

example (H : BijectiveHopfAlgebra k) :
    (RigidFiberPair.classification k).symm (Quotient.mk _ H) =
      ⟦RigidFiberPair.comodules H⟧ := rfl

example (H : BijectiveHopfAlgebra k) :
    IsTensorCategory k (RigidFiberPair.comodules H).C := inferInstance

#print axioms LeftDualFiberPair.comodules_coendHopf
#print axioms LeftDualFiberPair.coendComodulesIso
#print axioms LeftDualFiberPair.classification
#print axioms RigidFiberPair.comodules_coendHopf
#print axioms RigidFiberPair.coendComodulesIso
#print axioms RigidFiberPair.classification
