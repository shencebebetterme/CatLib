/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:56:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad
public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Reconstruction.Projective
public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Reconstruction.Split
public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Theorem
public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Adjoint
public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.InverseCrossing
public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Preservation

/-! # Hopf monads

Alain Bruguières and Alexis Virelizier,
[arXiv:math/0604180v2](https://arxiv.org/abs/math/0604180v2).
-/

open CatLib CatLib.Bimonad CatLib.MonadAlgebras

-- Lemmas 1.2 to 1.4, including the two-variable exchange case.
#check Element.correspondence
#check Element.central_iff
#check Element.inverse_iff
#check Element.invertible_iff
#check Element.automorphism
#check exchangeEquiv
#check Exchange.inverse_iff
#check Exchange.invertible_iff

-- Section 2. Tensor structure on the category of algebras.
#check IsBimonad
#check Bimonad.tensor
#check monoidal
#check forgetMonoidal
#check freeOplax
#check adjMonoidal

-- Section 3. The paper's left dual is Mathlib's right dual.
#check LeftAntipode
#check RightAntipode
#check Compatible.left_unique
#check Compatible.right_unique
#check Compatible.first
#check Compatible.second
#check Compatible.lift
#check Compatible.right_iff
#check Compatible.left_iff
#check Compatible.right_natural
#check Compatible.left_natural

-- Theorem 3.7, equations (24) to (31).
#check LeftAntipode.mul
#check LeftAntipode.unit
#check LeftAntipode.tensor
#check LeftAntipode.counit
#check RightAntipode.mul
#check RightAntipode.unit
#check RightAntipode.tensor
#check RightAntipode.counit

-- Theorem 3.8. The action formula, recovery, uniqueness and existence.
#check LeftAntipode.action
#check LeftAntipode.compatible
#check LeftAntipode.recover
#check LeftAntipode.instSubsingleton
#check LeftAntipode.iff_free
#check LeftAntipode.iff_rigid
#check RightAntipode.action
#check RightAntipode.compatible
#check RightAntipode.recover
#check RightAntipode.instSubsingleton
#check RightAntipode.iff_free
#check RightAntipode.iff_rigid
#check hopf_iff

-- Theorems 4.5 and 4.6.
#check rightOperator_iso
#check leftOperator_iso
#check projection_iso
#check projection_delta
#check RightModule
#check RightModule.Hom
#check RightModule.free
#check RightModule.Coinvariants
#check RightModule.Coinvariants.Preserved
#check RightModule.hasPreserved
#check RightModule.induce_f
#check RightModule.exists_descent
#check RightModule.decomposition
#check RightModule.decompositionIso
#check RightModule.essSurj
#check RightModule.equivalence_iff
#check RightModule.fundamental

-- Propositions 6.1, 6.3 and Maschke's theorem 6.5.
#check semisimple_iff_retract
#check semisimple_iff_split
#check separable_iff
#check separable_iff_element
#check NormalizedCointegral
#check cointegral_iff
#check cointegralSection
#check maschke

-- Theorems 8.5, 8.13 and Corollary 8.8.
#check RMatrix
#check Exchange.linear_iff
#check Exchange.reverse_iff
#check Exchange.forward_iff
#check RMatrix.crossing
#check RMatrix.braiding
#check RMatrix.ofBraiding
#check RMatrix.classification
#check RMatrix.antipodes
#check RMatrix.Twist
#check RMatrix.balanced_iff
#check RMatrix.twists
#check preferred
#check RMatrix.Twist.SelfDual
#check RMatrix.ribbon_iff

-- Theorem 9.1 and Remarks 9.2–9.3.
#check ofAdjunction
#check comparisonMonoidal
#check comparison_forget_μ
#check comparison_forget_ε
#check comparison_free_δ
#check comparison_free_η
#check left_of_adjunction
#check right_of_adjunction
#check hopf_of_adjunction
#check canonical

-- Theorem 9.4, including both actions on the bimodules.
#check FiniteEilenbergWatts.dual_basis
#check FiniteEilenbergWatts.bend_cup
#check FiniteEilenbergWatts.turn_cup
#check FiniteEilenbergWatts.projective_left
#check FiniteEilenbergWatts.projective_right
#check FiniteEilenbergWatts.biproj
#check FiniteEilenbergWatts.vector_desc
#check FiniteEilenbergWatts.right_projection
#check FiniteEilenbergWatts.left_projection
#check FiniteEilenbergWatts.tensor_left
#check FiniteEilenbergWatts.tensor_right
#check FiniteEilenbergWatts.projectives_monoidal
#check Fibre.Cut.restrict
#check Fibre.Cut.equivalence
#check Fibre.Cut.strict
#check Fibre.Cut.bimonad
#check Fibre.Cut.hopf
#check Fibre.Cut.monoidal
#check Fibre.Cut.linear
#check Fibre.Cut.extend_linear
#check Fibre.faithful
#check Fibre.adjoint
#check Fibre.Reconstructs
#check Fibre.reconstructs
#check Fibre.image_projective
#check Fibre.bimodules
#check Fibre.reconstruction

-- Corollary 9.5 for the algebra of functions on the set of simple classes.
#check GradedVec.bundle
#check GradedVec.bundle_full
#check GradedVec.bundle_faithful
#check GradedVec.merge_piece
#check GradedVec.piece_merge
#check GradedVec.productEquivalence
#check Fibre.split_base

-- Lemma 4.4 and universal integrals in Proposition 5.2 and Theorem 5.3.
#check Bimonad.Integral.Slide
#check Bimonad.Integral.slide_left
#check Bimonad.Integral.slide_right
#check Bimonad.Integral.Slide.counit
#check Bimonad.Integral.Slide.coassoc
#check Bimonad.Integral.Slide.colinear
#check Bimonad.Integral.rightEquiv
#check Bimonad.Integral.leftEquiv
#check Bimonad.Integral.transposeR
#check Bimonad.Integral.transposeL
#check Bimonad.Integral.dualR
#check Bimonad.Integral.dualL
#check Bimonad.Integral.doubleR
#check Bimonad.Integral.doubleL
#check Bimonad.Integral.equivalenceR
#check Bimonad.Integral.equivalenceL
#check Bimonad.Integral.Universal
#check Bimonad.Integral.Solution.universal
#check Bimonad.Integral.ofFork
#check Bimonad.Integral.converted_limit
#check Bimonad.Integral.test_right
#check Bimonad.Integral.test_left
#check Bimonad.Integral.right_exists
#check Bimonad.Integral.left_exists
#check Bimonad.Integral.inverseR
#check Bimonad.Integral.inverseL
#check Bimonad.Integral.universalR
#check Bimonad.Integral.universalL
#check Bimonad.Integral.integrals

-- Sovereign structures, §7 and the action on elements.
#check Bimonad.Sovereign.star_app
#check Bimonad.Sovereign.star_central
#check Bimonad.Sovereign.grouplike_iff
#check Bimonad.Sovereign.monoidal_iff
#check Bimonad.Sovereign.mate
#check Bimonad.Sovereign.anti
#check Bimonad.Sovereign.inverse
#check Bimonad.Sovereign.invertible
#check Bimonad.Sovereign.square
#check Bimonad.Sovereign.action
#check Bimonad.Sovereign.formula
#check Bimonad.Sovereign.bimonad
#check Bimonad.Sovereign.inverse_formula
#check Bimonad.Sovereign.square_element
#check Bimonad.Sovereign.bijective
#check Bimonad.Sovereign.linear_iff
#check Bimonad.Sovereign.lifts
#check Bimonad.Sovereign.adjoint_iff
#check Bimonad.Sovereign.pivots
#check Bimonad.Sovereign.involutory_iff
#check Bimonad.Sovereign.forget_iff
#check Bimonad.Sovereign.compare_iff
#check Bimonad.Sovereign.antipodes_iff

-- Drinfeld elements, Theorem 8.14 and Corollaries 8.15–16.
#check Bimonad.Sovereign.drinfeld_app
#check Bimonad.Sovereign.explicit
#check Bimonad.Sovereign.crossing
#check Bimonad.Sovereign.uncross
#check Bimonad.Sovereign.coproduct
#check Bimonad.Sovereign.counit
#check Bimonad.Sovereign.drinfeld_invertible
#check Bimonad.Sovereign.explicit_inverse
#check Bimonad.Sovereign.drinfeld_inner
#check Bimonad.Sovereign.twistPivotal
#check Bimonad.Sovereign.twists
#check Bimonad.Sovereign.twists_val
#check Bimonad.Sovereign.selfDual
#check Bimonad.Sovereign.ribbon
#check Bimonad.Sovereign.ribbon_square
#check Bimonad.Sovereign.involutory_twist

-- Propositions 5.6 and 5.7. Transport by the antipodes.
#check Bimonad.Integral.extend_right
#check Bimonad.Integral.evalR
#check Bimonad.Integral.evalL
#check Bimonad.Integral.transport_right
#check Bimonad.Integral.transport_left
#check Bimonad.Integral.turnR
#check Bimonad.Integral.turnL
#check Bimonad.Integral.transpose_right
#check Bimonad.Integral.transpose_left
#check Bimonad.Integral.adj_left
#check Bimonad.Integral.adj_right
#check Bimonad.Integral.from_left
#check Bimonad.Integral.from_right
#check Bimonad.Integral.bijection
#check Bimonad.Integral.scalarR
#check Bimonad.Integral.scalarL
#check Bimonad.Integral.universal_right
#check Bimonad.Integral.universal_left
#check Bimonad.Integral.preserves_universal
