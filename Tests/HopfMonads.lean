/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:56:07 +08:00
-/
module

import CatLib.CategoryTheory.Monoidal.Bimonad
import CatLib.CategoryTheory.AdjunctionHopfMonad.Monad
import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Reconstruction.Projective
import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Reconstruction.Split
import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Theorem
import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Adjoint
import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.InverseCrossing
import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Preservation

/-! # Hopf monads

Alain Bruguières and Alexis Virelizier,
[arXiv:math/0604180v2](https://arxiv.org/abs/math/0604180v2).
-/

open CatLib CatLib.Bimonad CatLib.MonadAlgebras

-- Lemmas 1.2 to 1.4, including the two-variable exchange case.
#print axioms Element.correspondence
#print axioms Element.central_iff
#print axioms Element.inverse_iff
#print axioms Element.invertible_iff
#print axioms Element.automorphism
#print axioms exchangeEquiv
#print axioms Exchange.inverse_iff
#print axioms Exchange.invertible_iff

-- Section 2. Tensor structure on the category of algebras.
#print axioms IsBimonad
#print axioms Bimonad.tensor
#print axioms monoidal
#print axioms forgetMonoidal
#print axioms freeOplax
#print axioms adjMonoidal

-- Section 3. The paper's left dual is Mathlib's right dual.
#print axioms LeftAntipode
#print axioms RightAntipode
#print axioms Compatible.left_unique
#print axioms Compatible.right_unique
#print axioms Compatible.first
#print axioms Compatible.second
#print axioms Compatible.lift
#print axioms Compatible.right_iff
#print axioms Compatible.left_iff
#print axioms Compatible.right_natural
#print axioms Compatible.left_natural

-- Theorem 3.7, equations (24) to (31).
#print axioms LeftAntipode.mul
#print axioms LeftAntipode.unit
#print axioms LeftAntipode.tensor
#print axioms LeftAntipode.counit
#print axioms RightAntipode.mul
#print axioms RightAntipode.unit
#print axioms RightAntipode.tensor
#print axioms RightAntipode.counit

-- Theorem 3.8. The action formula, recovery, uniqueness and existence.
#print axioms LeftAntipode.action
#print axioms LeftAntipode.compatible
#print axioms LeftAntipode.recover
#print axioms LeftAntipode.instSubsingleton
#print axioms LeftAntipode.iff_free
#print axioms LeftAntipode.iff_rigid
#print axioms RightAntipode.action
#print axioms RightAntipode.compatible
#print axioms RightAntipode.recover
#print axioms RightAntipode.instSubsingleton
#print axioms RightAntipode.iff_free
#print axioms RightAntipode.iff_rigid
#print axioms hopf_iff

-- Theorems 4.5 and 4.6.
#print axioms rightOperator_iso
#print axioms leftOperator_iso
#print axioms projection_iso
#print axioms projection_delta
#print axioms RightModule
#print axioms RightModule.Hom
#print axioms RightModule.free
#print axioms RightModule.Coinvariants
#print axioms RightModule.Coinvariants.Preserved
#print axioms RightModule.hasPreserved
#print axioms RightModule.induce_f
#print axioms RightModule.exists_descent
#print axioms RightModule.decomposition
#print axioms RightModule.decompositionIso
#print axioms RightModule.essSurj
#print axioms RightModule.equivalence_iff
#print axioms RightModule.fundamental

-- Propositions 6.1, 6.3 and Maschke's theorem 6.5.
#print axioms semisimple_iff_retract
#print axioms semisimple_iff_split
#print axioms separable_iff
#print axioms separable_iff_element
#print axioms NormalizedCointegral
#print axioms cointegral_iff
#print axioms cointegralSection
#print axioms maschke

-- Theorems 8.5, 8.13 and Corollary 8.8.
#print axioms RMatrix
#print axioms Exchange.linear_iff
#print axioms Exchange.reverse_iff
#print axioms Exchange.forward_iff
#print axioms RMatrix.crossing
#print axioms RMatrix.braiding
#print axioms RMatrix.ofBraiding
#print axioms RMatrix.classification
#print axioms RMatrix.antipodes
#print axioms RMatrix.Twist
#print axioms RMatrix.balanced_iff
#print axioms RMatrix.twists
#print axioms preferred
#print axioms RMatrix.Twist.SelfDual
#print axioms RMatrix.ribbon_iff

-- Theorem 9.1 and Remarks 9.2–9.3.
#print axioms ofAdjunction
#print axioms comparisonMonoidal
#print axioms comparison_forget_μ
#print axioms comparison_forget_ε
#print axioms comparison_free_δ
#print axioms comparison_free_η
#print axioms left_of_adjunction
#print axioms right_of_adjunction
#print axioms hopf_of_adjunction
#print axioms canonical

-- Theorem 9.4, including both actions on the bimodules.
#print axioms FiniteEilenbergWatts.dual_basis
#print axioms FiniteEilenbergWatts.bend_cup
#print axioms FiniteEilenbergWatts.turn_cup
#print axioms FiniteEilenbergWatts.projective_left
#print axioms FiniteEilenbergWatts.projective_right
#print axioms FiniteEilenbergWatts.biproj
#print axioms FiniteEilenbergWatts.vector_desc
#print axioms FiniteEilenbergWatts.right_projection
#print axioms FiniteEilenbergWatts.left_projection
#print axioms FiniteEilenbergWatts.tensor_left
#print axioms FiniteEilenbergWatts.tensor_right
#print axioms FiniteEilenbergWatts.projectives_monoidal
#print axioms Fibre.Cut.restrict
#print axioms Fibre.Cut.equivalence
#print axioms Fibre.Cut.strict
#print axioms Fibre.Cut.bimonad
#print axioms Fibre.Cut.hopf
#print axioms Fibre.Cut.monoidal
#print axioms Fibre.Cut.linear
#print axioms Fibre.Cut.extend_linear
#print axioms Fibre.faithful
#print axioms Fibre.adjoint
#print axioms Fibre.Reconstructs
#print axioms Fibre.reconstructs
#print axioms Fibre.image_projective
#print axioms Fibre.bimodules
#print axioms Fibre.reconstruction

-- Corollary 9.5 for the algebra of functions on the set of simple classes.
#print axioms GradedVec.bundle
#print axioms GradedVec.bundle_full
#print axioms GradedVec.bundle_faithful
#print axioms GradedVec.merge_piece
#print axioms GradedVec.piece_merge
#print axioms GradedVec.productEquivalence
#print axioms Fibre.split_base

-- Lemma 4.4 and universal integrals in Proposition 5.2 and Theorem 5.3.
#print axioms Bimonad.Integral.Slide
#print axioms Bimonad.Integral.slide_left
#print axioms Bimonad.Integral.slide_right
#print axioms Bimonad.Integral.Slide.counit
#print axioms Bimonad.Integral.Slide.coassoc
#print axioms Bimonad.Integral.Slide.colinear
#print axioms Bimonad.Integral.rightEquiv
#print axioms Bimonad.Integral.leftEquiv
#print axioms Bimonad.Integral.transposeR
#print axioms Bimonad.Integral.transposeL
#print axioms Bimonad.Integral.dualR
#print axioms Bimonad.Integral.dualL
#print axioms Bimonad.Integral.doubleR
#print axioms Bimonad.Integral.doubleL
#print axioms Bimonad.Integral.equivalenceR
#print axioms Bimonad.Integral.equivalenceL
#print axioms Bimonad.Integral.Universal
#print axioms Bimonad.Integral.Solution.universal
#print axioms Bimonad.Integral.ofFork
#print axioms Bimonad.Integral.converted_limit
#print axioms Bimonad.Integral.test_right
#print axioms Bimonad.Integral.test_left
#print axioms Bimonad.Integral.right_exists
#print axioms Bimonad.Integral.left_exists
#print axioms Bimonad.Integral.inverseR
#print axioms Bimonad.Integral.inverseL
#print axioms Bimonad.Integral.universalR
#print axioms Bimonad.Integral.universalL
#print axioms Bimonad.Integral.integrals

-- Sovereign structures, §7 and the action on elements.
#print axioms Bimonad.Sovereign.star_app
#print axioms Bimonad.Sovereign.star_central
#print axioms Bimonad.Sovereign.grouplike_iff
#print axioms Bimonad.Sovereign.monoidal_iff
#print axioms Bimonad.Sovereign.mate
#print axioms Bimonad.Sovereign.anti
#print axioms Bimonad.Sovereign.inverse
#print axioms Bimonad.Sovereign.invertible
#print axioms Bimonad.Sovereign.square
#print axioms Bimonad.Sovereign.action
#print axioms Bimonad.Sovereign.formula
#print axioms Bimonad.Sovereign.bimonad
#print axioms Bimonad.Sovereign.inverse_formula
#print axioms Bimonad.Sovereign.square_element
#print axioms Bimonad.Sovereign.bijective
#print axioms Bimonad.Sovereign.linear_iff
#print axioms Bimonad.Sovereign.lifts
#print axioms Bimonad.Sovereign.adjoint_iff
#print axioms Bimonad.Sovereign.pivots
#print axioms Bimonad.Sovereign.involutory_iff
#print axioms Bimonad.Sovereign.forget_iff
#print axioms Bimonad.Sovereign.compare_iff
#print axioms Bimonad.Sovereign.antipodes_iff

-- Drinfeld elements, Theorem 8.14 and Corollaries 8.15–16.
#print axioms Bimonad.Sovereign.drinfeld_app
#print axioms Bimonad.Sovereign.explicit
#print axioms Bimonad.Sovereign.crossing
#print axioms Bimonad.Sovereign.uncross
#print axioms Bimonad.Sovereign.coproduct
#print axioms Bimonad.Sovereign.counit
#print axioms Bimonad.Sovereign.drinfeld_invertible
#print axioms Bimonad.Sovereign.explicit_inverse
#print axioms Bimonad.Sovereign.drinfeld_inner
#print axioms Bimonad.Sovereign.twistPivotal
#print axioms Bimonad.Sovereign.twists
#print axioms Bimonad.Sovereign.twists_val
#print axioms Bimonad.Sovereign.selfDual
#print axioms Bimonad.Sovereign.ribbon
#print axioms Bimonad.Sovereign.ribbon_square
#print axioms Bimonad.Sovereign.involutory_twist

-- Propositions 5.6 and 5.7. Transport by the antipodes.
#print axioms Bimonad.Integral.extend_right
#print axioms Bimonad.Integral.evalR
#print axioms Bimonad.Integral.evalL
#print axioms Bimonad.Integral.transport_right
#print axioms Bimonad.Integral.transport_left
#print axioms Bimonad.Integral.turnR
#print axioms Bimonad.Integral.turnL
#print axioms Bimonad.Integral.transpose_right
#print axioms Bimonad.Integral.transpose_left
#print axioms Bimonad.Integral.adj_left
#print axioms Bimonad.Integral.adj_right
#print axioms Bimonad.Integral.from_left
#print axioms Bimonad.Integral.from_right
#print axioms Bimonad.Integral.bijection
#print axioms Bimonad.Integral.scalarR
#print axioms Bimonad.Integral.scalarL
#print axioms Bimonad.Integral.universal_right
#print axioms Bimonad.Integral.universal_left
#print axioms Bimonad.Integral.preserves_universal

-- Fusion characterizes both antipodes. Classification preserves the given exchange.
#print axioms Bimonad.hopf_iff_fusion
#print axioms Bimonad.bundled_ext
#print axioms Bimonad.RMatrix.ofBraiding_R
#print axioms Bimonad.RMatrix.ofBraiding_braiding
#print axioms Bimonad.RMatrix.ofBraiding_braided
#print axioms Bimonad.RMatrix.ofBraiding_strict

#print axioms Bimonad.Exchange.invertible_iff_free
#print axioms Bimonad.RMatrix.normalized
#print axioms CategoryTheory.Adjunction.braidingMatrix
#print axioms CategoryTheory.Adjunction.braidedComparison
#print axioms CategoryTheory.Adjunction.comparisonMatrix_eq
