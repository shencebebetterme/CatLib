/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:25:31 +08:00
-/
import CatLib.HopfAlgebra.QuantumDouble.Semisimple

/-! EGNO 7.18.14–15 over an arbitrary field. -/

open CatLib CatLib.QuantumDouble CatLib.IntegralPairing Coalgebra HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap

section Rotation

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

example (unimodular : HasCoincidentIntegrals (dualCounit k H))
    {I : H} (hI : I ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
    {ι : Type*} (r : Coalgebra.Repr k I ι) :
    comul (R := k) I =
      ∑ i ∈ r.index, antipode k (antipode k (r.right i)) ⊗ₜ[k] r.left i :=
  comul_leftIntegral_repr k H unimodular hI r

end Rotation

section Semisimple

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

example [IsSemisimpleRing H] (hc : IsCosemisimpleCoalgebra k H) :
    IsSemisimpleRing (Presented k H) :=
  isSemisimpleRing_double k H hc

example [IsSemisimpleRing H] [IsSemisimpleRing (WithConv (Module.Dual k H))] :
    IsSemisimpleRing (reconstructed k H) :=
  isSemisimpleRing_reconstructed k H

end Semisimple

#print axioms CatLib.hasCoincidentIntegrals_of_isSemisimpleRing
#print axioms CatLib.QuantumDouble.comul_leftIntegral
#print axioms CatLib.QuantumDouble.comul_leftIntegral_repr
#print axioms CatLib.QuantumDouble.integral_contraction
#print axioms CatLib.QuantumDouble.leftIntegral_product
#print axioms CatLib.QuantumDouble.isSemisimpleRing_reconstructed
#print axioms CatLib.QuantumDouble.isSemisimpleRing_presented
#print axioms CatLib.QuantumDouble.isSemisimpleRing_double
