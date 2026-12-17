/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Boundary
public import CatLib.TwoCategory.StateSum.Pointed.Defect
public import CatLib.TwoCategory.StateSum.Pointed.Gluing
public import CatLib.TwoCategory.StateSum.Pointed.Stokes
public import CatLib.TwoCategory.StateSum.Pointed.Transfer
public import CatLib.TwoCategory.StateSum.Unitary.Sewing

/-! # Gapped Boundary Theory of the Twisted Gauge Theory Model of Three-Dimensional Topological Orders

Hongyu Wang, Yingcheng Li, Yuting Hu and Yidun Wan (2018). [Source](https://arxiv.org/abs/1807.11083)

Prove subgroup and folded interface cancellation, transfer matrix composition and boundary reflection positivity.

[Paper 113 · scope and proofs](../../docs/papers/StateSum.md#p113)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check StateSum.subgroup_stokes
#check StateSum.sewing
#check StateSum.gluing
#check StateSum.insertion_move
#check StateSum.wave_sum
#check StateSum.interface_expansion
#check StateSum.transparent
#check StateSum.fixed_boundary
#check StateSum.wall_iff
#check StateSum.inflow
#check StateSum.bulk_match
#check StateSum.counterterm_boundary
#check StateSum.wall_cancellation
#check StateSum.subgroup_cancellation
#check StateSum.kernel_on
#check StateSum.defect
#check StateSum.subgroup
#check StateSum.interface_positive
#check StateSum.Boundary.Fills.closed
#check StateSum.Boundary.sewn_phase
#check StateSum.Boundary.gram
#check StateSum.Boundary.positive_of_fills
#check StateSum.Boundary.rank_eq
#check StateSum.Boundary.rank_le
#check StateSum.Transfer.matrix_append
#check StateSum.Transfer.gauge_append
#check StateSum.Transfer.relative_append
#check StateSum.Transfer.relative_move
#check StateSum.Transfer.relative_empty
