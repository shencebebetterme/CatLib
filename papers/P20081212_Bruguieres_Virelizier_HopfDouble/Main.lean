/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:04:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Words
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.OplaxCenter

/-! # The double of a Hopf monad

Alain Bruguières and Alexis Virelizier,
[arXiv:0812.2443v2](https://arxiv.org/abs/0812.2443v2).
-/

open CatLib CatLib.Bimonad CatLib.HopfDouble

-- Sections 2 and 3. Rigidity and the right adjoint of a Hopf monad.
#check Bimonad.hopf_iff
#check rightAdjointEquiv
#check adjointData
#check hopf_of_adjunction
#check comparisonMatrix
#check comparisonBraided

-- Section 4. Beck's four identities.
#check MonadAlgebras.Distributive
#check MonadAlgebras.Lifting.distributive

-- Proposition 5.3. The coend and universal-family presentations.
#check HopfDouble.Centralizer
#check Universal.equiv
#check Universal.iso
#check Universal.tensor
#check integrand
#check Family.coeff
#check Universal.isColimit
#check universalOfColimit
#check coend_iff
#check ofCoends

-- Section 5, for Hopf monads. The relative center uses the forgetful functor.
#check freeEquivalence
#check relative
#check relative_free
#check Relative.cross
#check Relative.crossing_tensor
#check Relative.crossing_reverse
#check Relative.reverse_crossing
#check Relative.unit_crossing
#check Relative.free
#check Relative.counit_spec
#check Relative.adjunction
#check Relative.monad
#check Relative.hopf
#check Relative.delta_spec
#check Relative.eta_spec
#check Relative.equivalence
#check Relative.over
#check HopfDouble.Centralizer.adjunction
#check HopfDouble.Centralizer.hopf
#check HopfDouble.Centralizer.matrix
#check HopfDouble.Centralizer.centerEquivalence
#check HopfDouble.Centralizer.braided

-- Theorem 6.1. Both defining formulas for the distributive law.
#check transpose_operator
#check transfer_bijective
#check preserve
#check Relative.omega
#check Relative.omega_spec
#check omega_partial
#check omega_coefficient
#check Relative.exchange
#check Relative.exchange_unit
#check Relative.exchange_mul
#check Relative.unit_linear
#check Relative.mul_linear
#check Relative.law
#check Relative.invertible
#check Relative.law_tensor
#check Relative.law_one

-- Sections 6.2 and 6.3. Theorems 6.4, 6.5 and 6.9.
#check Relative.doubleAdjunction
#check Relative.double
#check Relative.double_obj
#check Relative.double_map
#check Relative.double_unit
#check Relative.double_mul
#check Relative.double_hopf
#check Relative.matrix
#check matrix_formula
#check Relative.centerEquivalence
#check Relative.braided
#check Relative.centerIsomorphism
#check Relative.strict_unit
#check Relative.strict_tensor
#check Relative.over_base
#check Relative.inverse_over
#check Relative.recover_action
#check Relative.recover_central
#check crossing_formula
#check Relative.lifted
#check Relative.upstairs_action
#check Relative.upstairs_mul
#check Relative.upstairs_delta
#check moduleCoend_universal
#check moduleCoend_obj
#check moduleCoend_action
#check moduleCoend_exists
#check fromCoends_hopf
#check fromCoends_matrix
#check fromCoends_isomorphism

-- Lemmas 5.2 and 5.4 for centralizable endofunctors.
#check CatLib.HopfDouble.Centralizer.map
#check CatLib.HopfDouble.Centralizer.natural
#check CatLib.HopfDouble.Centralizer.part_nat
#check CatLib.HopfDouble.Centralizer.map_unique
#check CatLib.HopfDouble.Centralizer.functor
#check CatLib.HopfDouble.Centralizer.comparison
#check CatLib.HopfDouble.Centralizer.comparison_spec
#check CatLib.HopfDouble.Centralizer.comparison_unique
#check CatLib.HopfDouble.Centralizer.tensor_ext
#check CatLib.HopfDouble.Centralizer.peel
#check CatLib.HopfDouble.Centralizer.peel_spec
#check CatLib.HopfDouble.Centralizer.attach
#check CatLib.HopfDouble.Centralizer.peel_attach
#check CatLib.HopfDouble.Centralizer.attach_peel
#check CatLib.HopfDouble.Centralizer.step
#check CatLib.HopfDouble.Centralizer.Word
#check CatLib.HopfDouble.Centralizer.empty
#check CatLib.HopfDouble.Centralizer.cons
#check CatLib.HopfDouble.Centralizer.power
#check CatLib.HopfDouble.Centralizer.words
#check CatLib.HopfDouble.Centralizer.Word.factor
#check CatLib.HopfDouble.Centralizer.factorization

-- Theorem 5.6(a), Lemmas 5.17–18 and Theorem 5.12 for opmonoidal endofunctors.
#check CatLib.HopfDouble.Centralizer.split
#check CatLib.HopfDouble.Centralizer.crossing
#check CatLib.HopfDouble.Centralizer.cross
#check CatLib.HopfDouble.Centralizer.freeFamily
#check CatLib.HopfDouble.Centralizer.triple
#check CatLib.HopfDouble.Centralizer.crossing_tensor
#check CatLib.HopfDouble.Centralizer.unit
#check CatLib.HopfDouble.Centralizer.unit_natural
#check CatLib.HopfDouble.Centralizer.crossing_unit
#check CatLib.HopfDouble.Centralizer.unit_crossing
#check CatLib.HopfDouble.Centralizer.map_crossing
#check CatLib.HopfDouble.Centralizer.mul
#check CatLib.HopfDouble.Centralizer.mul_spec
#check CatLib.HopfDouble.Centralizer.mul_natural
#check CatLib.HopfDouble.Centralizer.mul_unit
#check CatLib.HopfDouble.Centralizer.mul_map_unit
#check CatLib.HopfDouble.Centralizer.TensorLaw
#check CatLib.HopfDouble.Centralizer.action_tensor_iff
#check CatLib.HopfDouble.Centralizer.mul_assoc
#check CatLib.HopfDouble.Centralizer.oplaxMonad
#check CatLib.HopfDouble.Centralizer.UnitLaw
#check CatLib.HopfDouble.Centralizer.Object
#check CatLib.HopfDouble.Centralizer.Object.forget
#check CatLib.HopfDouble.Centralizer.action_unit_iff
#check CatLib.HopfDouble.Centralizer.comm_iff
#check CatLib.HopfDouble.Centralizer.toCenter
#check CatLib.HopfDouble.Centralizer.toCenter_bijective
#check CatLib.HopfDouble.Centralizer.centerIso
#check CatLib.HopfDouble.Centralizer.over
#check CatLib.HopfDouble.Centralizer.inverse_over
