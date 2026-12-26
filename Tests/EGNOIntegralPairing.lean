/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:23:50 +08:00
-/
import CatLib.HopfAlgebra.IntegralPairingTrace
import CatLib.HopfAlgebra.IntegralPairingNakayama

open CatLib CatLib.IntegralPairing Module Coalgebra HopfAlgebra WithConv
open scoped RingTheory.LinearMap

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {L : WithConv (H →ₗ[k] k)} (hL : L ∈ leftIntegrals (dualCounit k H))

example (h : LinearMap.trace k H (antipode k ^ 2) ≠ 0) :
    IsSemisimpleRing H ∧ IsCosemisimpleCoalgebra k H :=
  (larson_radford k H).2 h

include hL in
example (h : HasCoincidentIntegrals (Bialgebra.counitAlgHom k H)) (x y : H) :
    L.ofConv (y * antipode k (antipode k x)) = L.ofConv (x * y) :=
  nakayama_of_coincident k H h hL x y

#check integral_switch
#check nakayama
#check nakayama_inverse
#check trace_eq
#check larson_radford

#print axioms CatLib.IntegralPairing.dualCounit
#print axioms CatLib.IntegralPairing.exists_leftIntegral
#print axioms CatLib.IntegralPairing.exists_dual_leftIntegral
#print axioms CatLib.IntegralPairing.contract_leftIntegral
#print axioms CatLib.IntegralPairing.integral_switch
#print axioms CatLib.IntegralPairing.form_bijective
#print axioms CatLib.IntegralPairing.apply_leftIntegral_ne_zero
#print axioms CatLib.IntegralPairing.finrank_leftIntegrals
#print axioms CatLib.IntegralPairing.exists_normalized_pair
#print axioms CatLib.IntegralPairing.integral_expansion
#print axioms CatLib.IntegralPairing.distinguishedCharacter
#print axioms CatLib.IntegralPairing.character_inverse
#print axioms CatLib.IntegralPairing.character_antipode_sq
#print axioms CatLib.IntegralPairing.contraction_bijective
#print axioms CatLib.IntegralPairing.nakayama
#print axioms CatLib.IntegralPairing.nakayama_inverse
#print axioms CatLib.IntegralPairing.nakayama_unimodular
#print axioms CatLib.IntegralPairing.nakayama_of_coincident
#print axioms CatLib.IntegralPairing.trace_comp_antipode
#print axioms CatLib.IntegralPairing.trace_eq
#print axioms CatLib.IntegralPairing.trace_antipode_sq
#print axioms CatLib.IntegralPairing.semisimple_iff_trace_antipode_sq_ne_zero
#print axioms CatLib.IntegralPairing.larson_radford

#print axioms CatLib.IntegralPairing.exists_frobenius
#print axioms CatLib.IntegralPairing.semisimple_iff_unique_normalized
#print axioms CatLib.IntegralPairing.coincident_iff_distinguishedCharacter
#print axioms CatLib.HopfModulus.antipode_fourth

example (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] :
    Module.finrank k (rightIntegrals (Bialgebra.counitAlgHom k H)) = 1 :=
  finrank_rightIntegrals k H

example (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (m : HopfModulus k H) :
    HasCoincidentIntegrals (Bialgebra.counitAlgHom k H) ↔ m.character = Bialgebra.counitAlgHom k H :=
  m.coincident_iff

example (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsSemisimpleRing H] (m : HopfModulus k H) :
    m.character = Bialgebra.counitAlgHom k H :=
  m.character_eq_counit
