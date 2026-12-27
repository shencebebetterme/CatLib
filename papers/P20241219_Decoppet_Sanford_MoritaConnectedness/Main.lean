/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Dual
public import CatLib.TwoCategory.Structural.Connected.Finite
public import CatLib.TwoCategory.Structural.Connected.Fusion
public import CatLib.TwoCategory.Structural.Connected.Reconstruction
public import CatLib.TwoCategory.Structural.Connected.Tensor
public import CatLib.TwoCategory.Structural.Connected.Unit
public import CatLib.TwoCategory.Structural.Cover.Block
public import CatLib.TwoCategory.Structural.Cover.Comparison
public import CatLib.TwoCategory.Structural.Cover.Connectivity
public import CatLib.TwoCategory.Structural.Cover.Extension
public import CatLib.TwoCategory.Structural.Cover.Klein
public import CatLib.TwoCategory.Structural.Cover.Neutral
public import CatLib.TwoCategory.Structural.Cover.Pullback
public import CatLib.TwoCategory.Structural.Cover.Summands
public import CatLib.TwoCategory.Structural.Cover.Symmetry
public import CatLib.TwoCategory.Structural.Cover.Trivialization
public import CatLib.TwoCategory.Structural.Witt.Action
public import CatLib.TwoCategory.Structural.Witt.Relation
public import CatLib.TwoCategory.Suspension.Classification

/-! # Compact Semisimple Tensor 2-Categories are Morita Connected

Thibault D. Décoppet and Sean Sanford (2024). [Source](https://arxiv.org/abs/2412.15019)

Reconstruct the unit component, prove a support criterion for connectedness and trivialize scalar twists on finite covers.

[Paper 106 · scope and proofs](../../docs/papers/Structural.md#p106)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Component.connected
#check Component.inclusion_iff
#check Component.reconstructionOfSeparable
#check Gray.MonoidStructure.unitComponent
#check Gray.MonoidStructure.DualPair.right_condenses
#check Gray.MonoidStructure.DualPair.left_condenses
#check Gray.IsFusion.unitComponent
#check Gray.IsFusion.connected_unitComponent
#check Gray.IsFusion.componentReconstruction
#check Gray.IsFusion.regularLoops
#check Gray.IsFusion.regularLoops_functor
#check Gray.IsFusion.reconstruction_iff
#check connected_iff_condenses
#check Gray.IsFusion.connected_iff
#check Gray.IsFusion.equivalent_iff_omega
#check TwoCategory.generates_iff_linked
#check TwoCategory.DirectSum.simple_inclusion
#check Structural.connected_iff
#check Structural.connected_of_summands
#check Structural.comparison_iff
#check Structural.translation_iff_nondegenerate
#check Structural.translation_iff_loops
#check Structural.related_iff
#check Structural.related_iff_lagrangian
#check Structural.classifyAdd
#check Structural.present_tensor
#check Structural.present_reverse
#check Structural.zero_iff
#check Structural.unique_anisotropic
#check Structural.Twist.projection
#check Structural.Twist.kernel_comm
#check Structural.Twist.boundary
#check Structural.Twist.kernel_size
#check Structural.Resolution.exists_resolution
#check Structural.Resolution.nonsplit
#check Structural.Resolution.monoidal
#check Structural.Resolution.presentation
#check Structural.Resolution.transitive
#check Structural.Resolution.ratio_cocycle
#check Structural.Resolution.weight_eq
#check Structural.Resolution.kernelCosets
#check Structural.Resolution.translate
#check Structural.Resolution.full_support
#check Structural.Resolution.base
#check Structural.Resolution.simple_base
#check Structural.Resolution.neutral
#check Structural.Resolution.shift_label
#check Structural.Resolution.neutralEquivalence
#check Structural.Resolution.neutralLine
#check Structural.Resolution.translatedLine
#check Structural.Resolution.translation
#check Structural.Resolution.permutation_kernel
#check Structural.Resolution.trivial_action_iff
#check Structural.Resolution.localComparison
#check Structural.Resolution.reconstruction
#check Structural.Resolution.reduction
#check Structural.Resolution.compare
#check Structural.Resolution.dimension_block
#check Structural.Resolution.loop_dimension
#check Structural.Resolution.line_summand
#check Structural.Resolution.line_simple
#check Structural.Span.relative
#check Structural.Span.cocycle
#check Structural.Span.stabilizer
#check Structural.BinaryCover.nonsplit
#check Structural.BinaryCover.order
#check Structural.BinaryCover.diagonal_rank
#check Structural.BinaryCover.dimension_block
#check Structural.CentralAction.complete_iff
#check Structural.CentralAction.embedding
#check Structural.CentralAction.equivalence
#check Pointed.Rep.cosets_mk
