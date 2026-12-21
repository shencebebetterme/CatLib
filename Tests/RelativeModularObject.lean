/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:54:38 +08:00
-/
module

import CatLib.TensorCategory.RelativeModular.Perfect
import CatLib.TensorCategory.RelativeModular.Twists
import CatLib.HopfAlgebra.RelativeModular.Right
import CatLib.TensorCategory.RelativeModular.Centralizer
import CatLib.TensorCategory.RelativeModular.Invertible
import CatLib.TensorCategory.RelativeModular.General
import CatLib.TensorCategory.Distinguished.Cayley
import CatLib.TensorCategory.Distinguished.ModularOpposite
import CatLib.TensorCategory.RelativeModular.ModularFunction
import CatLib.TensorCategory.RelativeModular.ModuleFormula
import CatLib.TensorCategory.RelativeModular.UnimodularModules
import CatLib.TensorCategory.RelativeModular.LeftFormula
import CatLib.TensorCategory.RelativeModular.BosonFormula
import CatLib.TensorCategory.RelativeModular.Dominant
import CatLib.TensorCategory.RelativeModular.BosonRestriction

/-! # The relative modular object and Frobenius extensions of finite Hopf algebras

Kenichi Shimizu, [arXiv:1412.0211v3](https://arxiv.org/abs/1412.0211v3).
-/

open CatLib

-- Equations (1.1) and (1.2).
#print axioms HopfExtension.modular_spec
#print axioms HopfExtension.relative_apply
#print axioms HopfExtension.beta_apply
#print axioms HopfExtension.beta_wind
#print axioms HopfExtension.modular_beta

-- Lemma 4.3 and Definition 4.4.
#print axioms RelativeModular.left
#print axioms RelativeModular.right
#print axioms RelativeModular.rightTensor
#print axioms RelativeModular.leftTensor
#print axioms RelativeModular.preserves_iff
#print axioms RelativeModular.left_exact_iff
#print axioms RelativeModular.right_exact_iff
#print axioms RelativeModular.perfect
#print axioms RelativeModular.IsRelative
#print axioms RelativeModular.further
#print axioms RelativeModular.recover
#print axioms RelativeModular.exists_iff

-- Proposition 4.6 and Proposition 4.7 (1)–(2).
#print axioms RelativeModular.comparison
#print axioms RelativeModular.comparisonLeft
#print axioms RelativeModular.criterion
#print axioms RelativeModular.unique
#print axioms RelativeModular.twistLeft
#print axioms RelativeModular.untwist
#print axioms RelativeModular.untwistLeft
#print axioms RelativeModular.left_unique
#print axioms RelativeModular.inverse_unique
#print axioms RelativeModular.inverse_left_unique
#print axioms RelativeModular.frobenius_iff

-- Theorem 4.8.
#print axioms TensorFunctor.doubleRight_distinguished
#print axioms RelativeModular.solve
#print axioms RelativeModular.formula_of_pairings
#print axioms RelativeModular.formula
#print axioms RelativeModular.frobenius

-- Remark 4.9 and (1.3), by integral duality.
#print axioms HopfExtension.pairing_apply
#print axioms HopfExtension.rotate
#print axioms HopfExtension.transfer_apply
#print axioms HopfExtension.transfer_right
#print axioms HopfExtension.transfer_left
#print axioms HopfExtension.rightHom
#print axioms HopfExtension.compare_bijective
#print axioms HopfExtension.comparison_apply
#print axioms HopfExtension.Intertwines
#print axioms HopfExtension.twisted
#print axioms HopfExtension.relative_iff
#print axioms HopfExtension.trivial_of_comparison
#print axioms HopfExtension.frobenius_iff
#print axioms HopfExtension.projective_of_baseChange
#print axioms HopfExtension.projective_left
#print axioms HopfExtension.projective_right
#print axioms HopfExtension.Frobenius
#print axioms HopfExtension.fischman_montgomery_schneider
#print axioms HopfExtension.extension_iff

-- Proposition 4.7(3), the relative half-braiding.
#print axioms RelativeModular.pull
#print axioms RelativeModular.pull_counit
#print axioms RelativeModular.pull_unique
#print axioms RelativeModular.pull_joined
#print axioms RelativeModular.double_left
#print axioms RelativeModular.double_right
#print axioms RelativeModular.pull_ext
#print axioms RelativeModular.crossing
#print axioms RelativeModular.crossing_counit
#print axioms RelativeModular.crossing_tensor
#print axioms RelativeModular.half
#print axioms RelativeModular.centralizer
#print axioms RelativeModular.IsRelative.centralizes

-- Propositions 4.6 and 4.7(2) with simple unit, including (4.5) and (4.6).
#print axioms RelativeModular.test_first
#print axioms RelativeModular.test_second
#print axioms RelativeModular.flipEquiv
#print axioms RelativeModular.flip_spec
#print axioms RelativeModular.flipMap_isIso
#print axioms RelativeModular.flip_natural
#print axioms RelativeModular.represent
#print axioms RelativeModular.represent_mate
#print axioms RelativeModular.represent_natural
#print axioms RelativeModular.compare_natural
#print axioms RelativeModular.cancel
#print axioms RelativeModular.invertible_of_cap_source
#print axioms RelativeModular.IsRelative.invertible
#print axioms RelativeModular.four_twists
#print axioms RelativeModular.outer_twists
#print axioms RelativeModular.outer_units

-- Sections 3 and 4 over arbitrary fields, including nonsimple units.
#print axioms ProjectiveNakayama.exists_pair
#print axioms ProjectiveNakayama.exists_preimage
#print axioms ProjectiveNakayama.Pair.ι_natural
#print axioms ProjectiveNakayama.Pair.coend
#print axioms Radford.modular
#print axioms Radford.modularPair
#print axioms Radford.Pairing.unique
#print axioms Radford.modular_invertible
#print axioms Radford.modular_distinguished
#print axioms Radford.modular_equivalence
#print axioms Radford.modularLeft
#print axioms Radford.modularMonoidal
#print axioms RelativeModular.towers
#print axioms RelativeModular.cancelLeft
#print axioms RelativeModular.general_formula
#print axioms RelativeModular.general_frobenius

-- Definition 3.10, the universal arrow from J to right tensoring.
#print axioms Radford.Cayley.J_rex
#print axioms Radford.Cayley.adjunction
#print axioms Radford.Cayley.adjunction_natural

-- Corollary 3.15.
#print axioms Radford.modular_reverse
#print axioms Radford.modular_opposite

-- The integral object and the free-module calculation for Sections 5 and 6.
#print axioms Augmented.exists_integral
#print axioms Augmented.Integral.invariants
#print axioms Augmented.exists_pair
#print axioms Augmented.Integral.underlying
#print axioms Augmented.Integral.into_multiply
#print axioms Augmented.Integral.action
#print axioms Augmented.Integral.formula
#print axioms Augmented.Integral.character
#print axioms Augmented.Integral.invertible

-- Finite Hopf monads and the integral formula under a single fusion isomorphism.
#print axioms FiniteEndofunctor.of_comparison
#print axioms doubleDual_of_conservative
#print axioms FiniteLift.left
#print axioms FiniteLift.right
#print axioms Bimonad.fusion_iff
#print axioms Bimonad.finiteAlgebras
#print axioms Augmented.Integral.invertible_of_fusion
#print axioms Augmented.Integral.module_formula
#print axioms Augmented.module_formula

-- Definition 5.1, Theorem 5.2 and the right-module criterion of Corollary 5.4.
#print axioms CentralHopf.Central.oplax
#print axioms CentralHopf.Bialgebra.bimonad
#print axioms CentralHopf.step_iso
#print axioms CentralHopf.Bialgebra.fusion
#print axioms CentralHopf.Data.modules
#print axioms CentralHopf.Data.formula
#print axioms CentralHopf.Data.formula_of_character
#print axioms CentralHopf.braided
#print axioms CentralHopf.diagonal
#print axioms CentralHopf.braided_formula
#print axioms CentralHopf.Data.integral_invertible
#print axioms CentralHopf.Data.unimodular

-- Corollaries 5.3–5.4, the change of side and the left modular function.
#print axioms CentralHopf.antipode_other
#print axioms CentralHopf.antipode_iso
#print axioms CentralHopf.reverseHopf
#print axioms CentralHopf.leftData
#print axioms CentralHopf.leftFunction
#print axioms CentralHopf.leftIntegral
#print axioms CentralHopf.left_character
#print axioms CentralHopf.left_formula
#print axioms CentralHopf.left_unimodular

-- Theorem 6.1 and Corollary 6.2 without an adjoint hypothesis on the center.
#print axioms CentralHopf.Bosonization.data
#print axioms IsTensorInvertible.iso_of_mono
#print axioms CentralHopf.Data.ofMono
#print axioms CentralHopf.Bosonization.underlying
#print axioms CentralHopf.Bosonization.underlying_character
#print axioms CentralHopf.Bosonization.formula_of_left
#print axioms CentralHopf.Bosonization.unimodular_of_left
#print axioms CentralHopf.Bosonization.formula

-- Dominant functors and the Frobenius criterion over arbitrary fields.
#print axioms SimpleProjectiveCovers.exists_iso_cover
#print axioms ProjectiveLifting.zero_iff
#print axioms ProjectiveLifting.defect_biproduct
#print axioms ProjectiveLifting.bound
#print axioms ProjectiveLifting.cover_orthogonal
#print axioms ProjectiveLifting.generator_summand
#print axioms ProjectiveLifting.contract_tensor
#print axioms ProjectiveLifting.iterate
#print axioms ProjectiveLifting.projective_cover
#print axioms ProjectiveLifting.preserves
#print axioms RelativeModular.dominant_frobenius

-- Internal Hopf extensions, Theorem 5.5 and Corollary 6.3.
#print axioms RightModules.freeMap
#print axioms RightModules.restriction_dominant
#print axioms RightModules.restriction_exact
#print axioms CentralHopf.restrict_split
#print axioms CentralHopf.restrictionCore
#print axioms CentralHopf.restrictCharacterIso
#print axioms CentralHopf.cancel_duals
#print axioms CentralHopf.restriction_iff
#print axioms CentralHopf.braided_restriction_iff
#print axioms CentralHopf.braided_extension
#print axioms CentralHopf.Bosonization.baseMap
#print axioms CentralHopf.Bosonization.slide
#print axioms CentralHopf.Bosonization.character_restriction
#print axioms CentralHopf.Bosonization.restriction_of_left
#print axioms CentralHopf.Bosonization.restriction
#print axioms CentralHopf.Bosonization.extension_criterion
