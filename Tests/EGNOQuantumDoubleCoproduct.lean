/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:19:18 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.Antipode

open CatLib.QuantumDouble Coalgebra
open scoped TensorProduct RingTheory.LinearMap

#check coaction_tensor
#check dualOperator_tensor
#check dualOperator_unit
#check counit_ofAlgebra
#check counit_ofDualLinear
#check comul_ofAlgebra
#check comul_ofDualLinear
#check ofBialgebra
#check ofBialgebra_apply
#check dualCopEquiv
#check dualCopCoalgebra
#check dualCop_comul
#check dualCopBialgebra
#check dualCopHopfAlgebra
#check ofDualBialgebra
#check antipode_ofAlgebra
#check antipode_ofDual
#check antipode_ofDualLinear

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

-- On the underlying tensor space both coproducts now reduce definitionally.
example (φ : WithConv (Module.Dual k H)) :
    dualComul k H φ = Hopf.Dual.comul k H φ := rfl

example (φ : WithConv (Module.Dual k H)) :
    letI := dualCopHopfAlgebra k H
    comul (R := k) φ = dualCopComul k H φ := rfl

example (a : H) :
    comul (R := k) (ofAlgebra k H a) =
      TensorProduct.map (ofAlgebra k H).toLinearMap (ofAlgebra k H).toLinearMap
        (comul (R := k) a) :=
  comul_ofAlgebra k H a

example (φ : WithConv (Module.Dual k H)) :
    comul (R := k) (ofDualLinear k H φ) =
      TensorProduct.map (ofDualLinear k H) (ofDualLinear k H) (dualCopComul k H φ) :=
  comul_ofDualLinear k H φ

example (φ : WithConv (Module.Dual k H)) :
    ofDualLinear k H (dualCopAntipode k H φ) = HopfAlgebra.antipode k (ofDualLinear k H φ) :=
  (antipode_ofDualLinear k H φ).symm

noncomputable example :
    letI := dualCopHopfAlgebra k H
    WithConv (Module.Dual k H) →ₐc[k] reconstructed k H :=
  ofDualBialgebra k H

universe v
noncomputable example (A : Type v) [Ring A] [HopfAlgebra k A] [FiniteDimensional k A] :
    HopfAlgebra k (WithConv (Module.Dual k A)) :=
  dualCopHopfAlgebra k A

#print axioms CatLib.QuantumDouble.coaction_tensor
#print axioms CatLib.QuantumDouble.dualOperator_tensor
#print axioms CatLib.QuantumDouble.dualOperator_unit
#print axioms CatLib.QuantumDouble.counit_ofAlgebra
#print axioms CatLib.QuantumDouble.counit_ofDualLinear
#print axioms CatLib.QuantumDouble.comul_ofAlgebra
#print axioms CatLib.QuantumDouble.comul_ofDualLinear
#print axioms CatLib.QuantumDouble.ofBialgebra
#print axioms CatLib.QuantumDouble.dualCopEquiv_comul
#print axioms CatLib.QuantumDouble.dualCop_comul
#print axioms CatLib.QuantumDouble.dualCopHopfAlgebra
#print axioms CatLib.QuantumDouble.ofDualBialgebra
#print axioms CatLib.QuantumDouble.antipode_ofAlgebra
#print axioms CatLib.QuantumDouble.antipode_ofDual
#print axioms CatLib.QuantumDouble.antipode_ofDualLinear
