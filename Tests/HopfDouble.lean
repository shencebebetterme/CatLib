/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:04:35 +08:00
-/
module

import CatLib.CategoryTheory.Monoidal.Bimonad.Double

/-! # The double of a Hopf monad

Alain Bruguières and Alexis Virelizier,
[arXiv:0812.2443v2](https://arxiv.org/abs/0812.2443v2).
-/

open CatLib CatLib.Bimonad CatLib.HopfDouble

-- Sections 2 and 3. Rigidity and the right adjoint of a Hopf monad.
#print axioms Bimonad.hopf_iff
#print axioms rightAdjointEquiv
#print axioms adjointData
#print axioms hopf_of_adjunction
#print axioms comparisonMatrix
#print axioms comparisonBraided

-- Section 4. Beck's four identities.
#print axioms MonadAlgebras.Distributive
#print axioms MonadAlgebras.Lifting.distributive

-- Proposition 5.3. The coend and universal-family presentations.
#print axioms HopfDouble.Centralizer
#print axioms Universal.equiv
#print axioms Universal.iso
#print axioms Universal.tensor
#print axioms integrand
#print axioms Family.coeff
#print axioms Universal.isColimit
#print axioms universalOfColimit
#print axioms coend_iff
#print axioms ofCoends

-- Section 5, for Hopf monads. The relative center uses the forgetful functor.
#print axioms freeEquivalence
#print axioms relative
#print axioms relative_free
#print axioms Relative.cross
#print axioms Relative.crossing_tensor
#print axioms Relative.crossing_reverse
#print axioms Relative.reverse_crossing
#print axioms Relative.unit_crossing
#print axioms Relative.free
#print axioms Relative.counit_spec
#print axioms Relative.adjunction
#print axioms Relative.monad
#print axioms Relative.hopf
#print axioms Relative.delta_spec
#print axioms Relative.eta_spec
#print axioms Relative.equivalence
#print axioms Relative.over
#print axioms HopfDouble.Centralizer.adjunction
#print axioms HopfDouble.Centralizer.hopf
#print axioms HopfDouble.Centralizer.matrix
#print axioms HopfDouble.Centralizer.centerEquivalence
#print axioms HopfDouble.Centralizer.braided

-- Theorem 6.1. Both defining formulas for the distributive law.
#print axioms transpose_operator
#print axioms transfer_bijective
#print axioms preserve
#print axioms Relative.omega
#print axioms Relative.omega_spec
#print axioms omega_partial
#print axioms omega_coefficient
#print axioms Relative.exchange
#print axioms Relative.exchange_unit
#print axioms Relative.exchange_mul
#print axioms Relative.unit_linear
#print axioms Relative.mul_linear
#print axioms Relative.law
#print axioms Relative.invertible
#print axioms Relative.law_tensor
#print axioms Relative.law_one

-- Sections 6.2 and 6.3. Theorems 6.4, 6.5 and 6.9.
#print axioms Relative.doubleAdjunction
#print axioms Relative.double
#print axioms Relative.double_obj
#print axioms Relative.double_map
#print axioms Relative.double_unit
#print axioms Relative.double_mul
#print axioms Relative.double_hopf
#print axioms Relative.matrix
#print axioms matrix_formula
#print axioms Relative.centerEquivalence
#print axioms Relative.braided
#print axioms Relative.centerIsomorphism
#print axioms Relative.strict_unit
#print axioms Relative.strict_tensor
#print axioms Relative.over_base
#print axioms Relative.inverse_over
#print axioms Relative.recover_action
#print axioms Relative.recover_central
#print axioms crossing_formula
#print axioms Relative.lifted
#print axioms Relative.upstairs_action
#print axioms Relative.upstairs_mul
#print axioms Relative.upstairs_delta
#print axioms moduleCoend_universal
#print axioms moduleCoend_obj
#print axioms moduleCoend_action
#print axioms moduleCoend_exists
#print axioms fromCoends_hopf
#print axioms fromCoends_matrix
#print axioms fromCoends_isomorphism
