/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:56:07 +08:00
-/
module

import CatLib.CategoryTheory.Monoidal.Bimonad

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
