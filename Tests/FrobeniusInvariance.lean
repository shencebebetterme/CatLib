/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:01:27 +08:00
-/
module

import CatLib.CategoryTheory.Monoidal.StringDiagram.Components
import CatLib.CategoryTheory.Monoidal.YangBaxterTransport
import papers.P20090422_McCurdy_Street_FrobeniusInvariance.Proposition38
import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Criteria
import CatLib.CategoryTheory.Monoidal.StringDiagram.Network.Connectivity
import CatLib.CategoryTheory.Monoidal.YangBaxterFamily
import CatLib.CategoryTheory.Monoidal.PrebimonoidalBraiding
import CatLib.CategoryTheory.Monoidal.WeakBimonoid
import CatLib.CategoryTheory.Monoidal.WeakDistributiveLaw

/-! # What Separable Frobenius Monoidal Functors Preserve

Micah Blake McCurdy and Ross Street,
[arXiv:0904.3449v4](https://arxiv.org/abs/0904.3449v4).
-/

open CatLib CatLib.StringDiagram

-- Sections 2 and 3. Bracketed multi-input morphisms and equation (3.1).
#print axioms IsFrobeniusMonoidal
#print axioms IsSeparableFrobenius
#print axioms Boundary.join
#print axioms Boundary.split
#print axioms Boundary.conjugate
#print axioms Diagram.Label
#print axioms Diagram.value
#print axioms Diagram.transport
#print axioms Diagram.Preserved

-- The four constructions in Figures 2 and 5 and their reflections.
#print axioms Boundary.cancels_wire
#print axioms Boundary.Positive.cancels
#print axioms Boundary.forward_overlap
#print axioms Boundary.backward_overlap
#print axioms Frame.attach_after
#print axioms Frame.attach_before
#print axioms Move.join_hom
#print axioms Move.split_hom
#print axioms Diagram.Glued.preserved
#print axioms Diagram.Connected.preserved
#print axioms Diagram.Tree.preserved

-- The converse tests, including closed components.
#print axioms Counter.test
#print axioms Diagram.test_weight
#print axioms Diagram.FrobeniusInvariant.zero_excess
#print axioms Diagram.Connected.cycles
#print axioms Colors.paint
#print axioms Colors.mass_conjugate
#print axioms Diagram.SeparableInvariant.two
#print axioms Diagram.Components.count
#print axioms Diagram.Components.unique

-- Theorems 3.1 and 3.3 in contraction form.
#print axioms Diagram.Components.separable_iff
#print axioms Diagram.Connected.frobenius_iff
#print axioms Diagram.Components.frobenius_iff

-- Corollaries 3.2, 3.6 and 3.7.
#print axioms YangBaxter.Weak
#print axioms YangBaxter.left_right
#print axioms YangBaxter.right_left
#print axioms YangBaxter.word_eq
#print axioms YangBaxter.lax
#print axioms YangBaxter.weak
#print axioms YangBaxter.weak_of_iso

-- Counterexample to Proposition 3.8.
#print axioms IsFrobeniusMonoidal.cartesian_product
#print axioms IsFrobeniusMonoidal.cartesianIso
#print axioms YangBaxter.sets_split
#print axioms YangBaxter.reset_weak
#print axioms YangBaxter.reset_not_iso
#print axioms YangBaxter.reset_not_conjugate

-- Theorems 3.1 and 3.3 on arbitrary progressive diagrams.
#print axioms Move.unique
#print axioms Block.interchange
#print axioms Block.sweep
#print axioms Block.Piece.after
#print axioms Block.Piece.before
#print axioms Block.Piece.forward
#print axioms Block.Piece.backward
#print axioms Block.intervals
#print axioms Block.Overlap.merge
#print axioms Block.slide_right
#print axioms Block.Row.cut
#print axioms Block.doubles_closed
#print axioms Block.Normal.count_eq
#print axioms Block.Normal.one
#print axioms Block.Normal.append
#print axioms Block.normal
#print axioms Block.match_label
#print axioms Diagram.colorings_power
#print axioms Diagram.contract
#print axioms Diagram.contract_tree
#print axioms Diagram.separable_iff
#print axioms Diagram.frobenius_iff

-- Theorems 3.1 and 3.3 on incidence multigraphs.
#print axioms respects_edges
#print axioms Ports.move
#print axioms Network.matrix_reframe
#print axioms Network.matrix_tensor
#print axioms Network.matrix_seq
#print axioms Network.matrix_box
#print axioms Network.assignments
#print axioms Network.connected_iff
#print axioms Network.mass_matrix
#print axioms Diagram.network
#print axioms Diagram.network_excess
#print axioms Diagram.network_matrix
#print axioms Diagram.count_components
#print axioms Diagram.connected_iff
#print axioms Diagram.tree_iff
#print axioms Diagram.connected_contraction
#print axioms Diagram.tree_contraction
#print axioms Diagram.separable_iff_connected
#print axioms Diagram.frobenius_iff_tree

-- Propositions 3.9 and 3.10 for families.
#print axioms Prebimonoidal.middle
#print axioms Prebimonoidal.Compatible
#print axioms Prebimonoidal.compatible_conjugate
#print axioms Prebimonoidal.conjugate_outer
#print axioms Prebimonoidal.conjugate_comp
#print axioms Prebimonoidal.Compatible.comp
#print axioms Prebimonoidal.Family
#print axioms Prebimonoidal.Braid.map
#print axioms Prebimonoidal.Family.image
#print axioms Prebimonoidal.Relative.comp
#print axioms Prebimonoidal.relative_image

-- Proposition 3.11 for strong monoidal functors.
#print axioms Prebimonoidal.middle_injective
#print axioms Prebimonoidal.preservesMiddle_iff
#print axioms Prebimonoidal.preservesMiddle
#print axioms Prebimonoidal.braidedOfPreservesMiddle

-- Corollary 3.4 and the weaker local crossing assumptions.
#print axioms Prebimonoidal.block_cross
#print axioms Prebimonoidal.block_outer
#print axioms Prebimonoidal.preservesMiddle_of_laxBraided
#print axioms WeakBimonoid.WeakUnit.map
#print axioms WeakBimonoid.WeakCounit.map
#print axioms WeakBimonoid.IsWeak
#print axioms WeakBimonoid.Multiplicative.map
#print axioms WeakBimonoid.lax_inverse
#print axioms WeakBimonoid.IsWeak.map_of_oplax
#print axioms WeakBimonoid.ConjugatesBraiding.lax
#print axioms WeakBimonoid.ConjugatesBraiding.oplax
#print axioms WeakBimonoid.IsWeak.map

-- Corollary 3.5.
#print axioms WeakDistributiveLaw.IsLaw
#print axioms WeakDistributiveLaw.IsLaw.map
