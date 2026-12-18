/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:36:50 +08:00
-/
module

import CatLib.FusionCategory.Indicators.AdjointTransport

/-! # The pivotal cover and Frobenius-Schur indicators

Kenichi Shimizu, [arXiv:1309.4539v4](https://arxiv.org/abs/1309.4539v4).
-/

open CatLib FusionCenter PivotalPair

-- Section 3. Duality comparisons.
#print axioms Frobenius.PivotalTransport.doubleComparison
#print axioms comparison_natural
#print axioms rightMate
#print axioms rightMate_eq
#print axioms leftMate
#print axioms leftMate_eq

-- Theorems 4.2 and 4.3.
#print axioms PivotalPair
#print axioms PivotalPair.forget
#print axioms forgetMonoidal
#print axioms PivotalPair.rigid
#print axioms pivotal
#print axioms pivotal_dim
#print axioms Preserves
#print axioms Over.functor
#print axioms Over.forget_eq
#print axioms Over.preserves_iff
#print axioms liftOver
#print axioms universal

-- Functoriality on tensor functors, Corollary 4.7 and Theorem 4.10.
#print axioms PivotalPair.image
#print axioms PivotalPair.map
#print axioms map_preserves
#print axioms map_equivalence
#print axioms coinduce
#print axioms coinduceEquiv
#print axioms PivotalPair.liftRight
#print axioms induce
#print axioms induceEquiv
#print axioms PivotalPair.liftLeft

-- Definition 5.1 and formulas (5.1) to (5.3).
#print axioms rotate
#print axioms rotate_pairings
#print axioms step
#print axioms positive
#print axioms closure_dual
#print axioms indicator
#print axioms indicator_iso
#print axioms indicator_dual
#print axioms indicator_scale
#print axioms step_pivotal

-- Theorems 5.2, 5.3 and 5.6.
#print axioms rotate_map
#print axioms word_append
#print axioms step_map
#print axioms positive_map
#print axioms indicator_map
#print axioms traceInvariant
#print axioms independent
#print axioms traceInvariant_map

-- Section 6. Theorems 6.1, 6.2 and the pivotal case of 6.7.
#print axioms PivotalPair.adjoint
#print axioms finiteAdjoint
#print axioms coinduce_unit
#print axioms adjoint_pivotal
#print axioms forgetSquare
#print axioms adjointIso
#print axioms adjoint_indicator
#print axioms adjoint_period
