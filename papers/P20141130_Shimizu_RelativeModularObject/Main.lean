/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:54:38 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Perfect
public import CatLib.TensorCategory.RelativeModular.Twists
public import CatLib.HopfAlgebra.RelativeModular.Right
public import CatLib.TensorCategory.RelativeModular.Centralizer
public import CatLib.TensorCategory.RelativeModular.Invertible
public import CatLib.TensorCategory.RelativeModular.General
public import CatLib.TensorCategory.Distinguished.Cayley
public import CatLib.TensorCategory.Distinguished.ModularOpposite
public import CatLib.TensorCategory.RelativeModular.ModularFunction
public import CatLib.TensorCategory.RelativeModular.ModuleFormula
public import CatLib.TensorCategory.RelativeModular.UnimodularModules
public import CatLib.TensorCategory.RelativeModular.LeftFormula
public import CatLib.TensorCategory.RelativeModular.BosonFormula
public import CatLib.TensorCategory.RelativeModular.Dominant
public import CatLib.TensorCategory.RelativeModular.BosonRestriction

/-! # The relative modular object and Frobenius extensions of finite Hopf algebras

Kenichi Shimizu, [arXiv:1412.0211v3](https://arxiv.org/abs/1412.0211v3).
-/

open CatLib

-- Equations (1.1) and (1.2).
#check HopfExtension.modular_spec
#check HopfExtension.relative_apply
#check HopfExtension.beta_apply
#check HopfExtension.beta_wind
#check HopfExtension.modular_beta

-- Lemma 4.3 and Definition 4.4.
#check RelativeModular.left
#check RelativeModular.right
#check RelativeModular.rightTensor
#check RelativeModular.leftTensor
#check RelativeModular.preserves_iff
#check RelativeModular.left_exact_iff
#check RelativeModular.right_exact_iff
#check RelativeModular.perfect
#check RelativeModular.IsRelative
#check RelativeModular.further
#check RelativeModular.recover
#check RelativeModular.exists_iff

-- Proposition 4.6 and Proposition 4.7 (1)–(2).
#check RelativeModular.comparison
#check RelativeModular.comparisonLeft
#check RelativeModular.criterion
#check RelativeModular.unique
#check RelativeModular.twistLeft
#check RelativeModular.untwist
#check RelativeModular.untwistLeft
#check RelativeModular.left_unique
#check RelativeModular.inverse_unique
#check RelativeModular.inverse_left_unique
#check RelativeModular.frobenius_iff

-- Theorem 4.8.
#check TensorFunctor.doubleRight_distinguished
#check RelativeModular.solve
#check RelativeModular.formula_of_pairings
#check RelativeModular.formula
#check RelativeModular.frobenius

-- Remark 4.9 and (1.3), by integral duality.
#check HopfExtension.pairing_apply
#check HopfExtension.rotate
#check HopfExtension.transfer_apply
#check HopfExtension.transfer_right
#check HopfExtension.transfer_left
#check HopfExtension.rightHom
#check HopfExtension.compare_bijective
#check HopfExtension.comparison_apply
#check HopfExtension.Intertwines
#check HopfExtension.twisted
#check HopfExtension.relative_iff
#check HopfExtension.trivial_of_comparison
#check HopfExtension.frobenius_iff
#check HopfExtension.projective_of_baseChange
#check HopfExtension.projective_left
#check HopfExtension.projective_right
#check HopfExtension.Frobenius
#check HopfExtension.fischman_montgomery_schneider
#check HopfExtension.extension_iff

-- Proposition 4.7(3), the relative half-braiding.
#check RelativeModular.pull
#check RelativeModular.pull_counit
#check RelativeModular.pull_unique
#check RelativeModular.pull_joined
#check RelativeModular.double_left
#check RelativeModular.double_right
#check RelativeModular.pull_ext
#check RelativeModular.crossing
#check RelativeModular.crossing_counit
#check RelativeModular.crossing_tensor
#check RelativeModular.half
#check RelativeModular.centralizer
#check RelativeModular.IsRelative.centralizes

-- Propositions 4.6 and 4.7(2) under rigidity, including (4.5) and (4.6).
#check RelativeModular.test_first
#check RelativeModular.test_second
#check RelativeModular.flipEquiv
#check RelativeModular.flip_spec
#check RelativeModular.flipMap_isIso
#check RelativeModular.flip_natural
#check RelativeModular.represent
#check RelativeModular.represent_mate
#check RelativeModular.represent_natural
#check RelativeModular.compare_natural
#check RelativeModular.cancel
#check RelativeModular.invertible_of_cap_source
#check RelativeModular.IsRelative.invertible
#check RelativeModular.four_twists
#check RelativeModular.outer_twists
#check RelativeModular.outer_units

-- Sections 3 and 4 over arbitrary fields, including nonsimple units.
#check ProjectiveNakayama.exists_pair
#check ProjectiveNakayama.exists_preimage
#check ProjectiveNakayama.Pair.ι_natural
#check ProjectiveNakayama.Pair.coend
#check Radford.modular
#check Radford.modularPair
#check Radford.Pairing.unique
#check Radford.modular_invertible
#check Radford.modular_distinguished
#check Radford.modular_equivalence
#check Radford.modularLeft
#check Radford.modularMonoidal
#check RelativeModular.towers
#check RelativeModular.cancelLeft
#check RelativeModular.general_formula
#check RelativeModular.general_frobenius

-- Definition 3.10, the universal arrow from J to right tensoring.
#check Radford.Cayley.J_rex
#check Radford.Cayley.adjunction
#check Radford.Cayley.adjunction_natural

-- Corollary 3.15.
#check Radford.modular_reverse
#check Radford.modular_opposite

-- The integral object and the free-module calculation for Sections 5 and 6.
#check Augmented.exists_integral
#check Augmented.Integral.invariants
#check Augmented.exists_pair
#check Augmented.Integral.underlying
#check Augmented.Integral.into_multiply
#check Augmented.Integral.action
#check Augmented.Integral.formula
#check Augmented.Integral.character
#check Augmented.Integral.invertible

-- Finite Hopf monads and the integral formula under a single fusion isomorphism.
#check FiniteEndofunctor.of_comparison
#check doubleDual_of_conservative
#check FiniteLift.left
#check FiniteLift.right
#check Bimonad.fusion_iff
#check Bimonad.finiteAlgebras
#check Augmented.Integral.invertible_of_fusion
#check Augmented.Integral.module_formula
#check Augmented.module_formula

-- Definition 5.1, Theorem 5.2 and the right-module criterion of Corollary 5.4.
#check CentralHopf.Central.oplax
#check CentralHopf.Bialgebra.bimonad
#check CentralHopf.step_iso
#check CentralHopf.Bialgebra.fusion
#check CentralHopf.Data.modules
#check CentralHopf.Data.formula
#check CentralHopf.Data.formula_of_character
#check CentralHopf.braided
#check CentralHopf.diagonal
#check CentralHopf.braided_formula
#check CentralHopf.Data.integral_invertible
#check CentralHopf.Data.unimodular

-- Corollaries 5.3–5.4, the change of side and the left modular function.
#check CentralHopf.antipode_other
#check CentralHopf.antipode_iso
#check CentralHopf.reverseHopf
#check CentralHopf.leftData
#check CentralHopf.leftFunction
#check CentralHopf.leftIntegral
#check CentralHopf.left_character
#check CentralHopf.left_formula
#check CentralHopf.left_unimodular

-- Theorem 6.1 and Corollary 6.2 without an adjoint hypothesis on the center.
#check CentralHopf.Bosonization.data
#check IsTensorInvertible.iso_of_mono
#check CentralHopf.Data.ofMono
#check CentralHopf.Bosonization.underlying
#check CentralHopf.Bosonization.underlying_character
#check CentralHopf.Bosonization.formula_of_left
#check CentralHopf.Bosonization.unimodular_of_left
#check CentralHopf.Bosonization.formula

-- Dominant functors and the Frobenius criterion over arbitrary fields.
#check SimpleProjectiveCovers.exists_iso_cover
#check ProjectiveLifting.zero_iff
#check ProjectiveLifting.defect_biproduct
#check ProjectiveLifting.bound
#check ProjectiveLifting.cover_orthogonal
#check ProjectiveLifting.generator_summand
#check ProjectiveLifting.contract_tensor
#check ProjectiveLifting.iterate
#check ProjectiveLifting.projective_cover
#check ProjectiveLifting.preserves
#check RelativeModular.dominant_frobenius

-- Internal Hopf extensions, Theorem 5.5 and Corollary 6.3.
#check RightModules.freeMap
#check RightModules.restriction_dominant
#check RightModules.restriction_exact
#check CentralHopf.restrict_split
#check CentralHopf.restrictionCore
#check CentralHopf.restrictCharacterIso
#check CentralHopf.cancel_duals
#check CentralHopf.restriction_iff
#check CentralHopf.braided_restriction_iff
#check CentralHopf.braided_extension
#check CentralHopf.Bosonization.baseMap
#check CentralHopf.Bosonization.slide
#check CentralHopf.Bosonization.character_restriction
#check CentralHopf.Bosonization.restriction_of_left
#check CentralHopf.Bosonization.restriction
#check CentralHopf.Bosonization.extension_criterion
