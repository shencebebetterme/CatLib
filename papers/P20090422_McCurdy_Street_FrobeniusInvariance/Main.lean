/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:01:24 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Components
public import CatLib.CategoryTheory.Monoidal.YangBaxterTransport
public import papers.P20090422_McCurdy_Street_FrobeniusInvariance.Proposition38
public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Criteria

/-! # What Separable Frobenius Monoidal Functors Preserve

Micah Blake McCurdy and Ross Street,
[arXiv:0904.3449v4](https://arxiv.org/abs/0904.3449v4).
-/

open CatLib CatLib.StringDiagram

-- Sections 2 and 3. Bracketed multi-input morphisms and equation (3.1).
#check IsFrobeniusMonoidal
#check IsSeparableFrobenius
#check Boundary.join
#check Boundary.split
#check Boundary.conjugate
#check Diagram.Label
#check Diagram.value
#check Diagram.transport
#check Diagram.Preserved

-- The four constructions in Figures 2 and 5 and their reflections.
#check Boundary.cancels_wire
#check Boundary.Positive.cancels
#check Boundary.forward_overlap
#check Boundary.backward_overlap
#check Frame.attach_after
#check Frame.attach_before
#check Move.join_hom
#check Move.split_hom
#check Diagram.Glued.preserved
#check Diagram.Connected.preserved
#check Diagram.Tree.preserved

-- The converse tests, including closed components.
#check Counter.test
#check Diagram.test_weight
#check Diagram.FrobeniusInvariant.zero_excess
#check Diagram.Connected.cycles
#check Colors.paint
#check Colors.mass_conjugate
#check Diagram.SeparableInvariant.two
#check Diagram.Components.count
#check Diagram.Components.unique

-- Theorems 3.1 and 3.3 in contraction form.
#check Diagram.Components.separable_iff
#check Diagram.Connected.frobenius_iff
#check Diagram.Components.frobenius_iff

-- Corollaries 3.2, 3.6 and 3.7.
#check YangBaxter.Weak
#check YangBaxter.left_right
#check YangBaxter.right_left
#check YangBaxter.word_eq
#check YangBaxter.lax
#check YangBaxter.weak
#check YangBaxter.weak_of_iso

-- Counterexample to Proposition 3.8.
#check IsFrobeniusMonoidal.cartesian_product
#check IsFrobeniusMonoidal.cartesianIso
#check YangBaxter.sets_split
#check YangBaxter.reset_weak
#check YangBaxter.reset_not_iso
#check YangBaxter.reset_not_conjugate

-- Theorems 3.1 and 3.3 on arbitrary progressive diagrams.
#check Move.unique
#check Block.interchange
#check Block.sweep
#check Block.Piece.after
#check Block.Piece.before
#check Block.Piece.forward
#check Block.Piece.backward
#check Block.intervals
#check Block.Overlap.merge
#check Block.slide_right
#check Block.Row.cut
#check Block.doubles_closed
#check Block.Normal.count_eq
#check Block.Normal.one
#check Block.Normal.append
#check Block.normal
#check Block.match_label
#check Diagram.colorings_power
#check Diagram.contract
#check Diagram.contract_tree
#check Diagram.separable_iff
#check Diagram.frobenius_iff
