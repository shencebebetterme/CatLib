/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Cycles
public import CatLib.TwoCategory.StateSum.Pointed.Examples
public import CatLib.TwoCategory.StateSum.Pointed.Fields
public import CatLib.TwoCategory.StateSum.Pointed.Gauss
public import CatLib.TwoCategory.StateSum.Pointed.Invariant
public import CatLib.TwoCategory.StateSum.Pointed.Normalization
public import CatLib.TwoCategory.StateSum.Pointed.Order
public import CatLib.TwoCategory.StateSum.Pointed.Pachner
public import CatLib.TwoCategory.StateSum.Pointed.Relabel
public import CatLib.TwoCategory.StateSum.Pointed.Sphere
public import CatLib.TwoCategory.StateSum.Pointed.Stokes
public import CatLib.TwoCategory.StateSum.Pointed.Surgery
public import CatLib.TwoCategory.StateSum.Pointed.Swap
public import CatLib.TwoCategory.StateSum.Pointed.Vertex
public import CatLib.TwoCategory.StateSum.Unitary.Evaluation
public import CatLib.TwoCategory.StateSum.Unitary.Pentagon
public import CatLib.TwoCategory.StateSum.Unitary.Pointed
public import CatLib.TwoCategory.StateSum.Unitary.Reflection

/-! # Twisted Gauge Theory Model of Topological Phases in Three Dimensions

Yidun Wan, Juven Wang and Huan He (2014). [Source](https://arxiv.org/abs/1409.3216)

Prove the pointed Pachner identities, descent to fourth cohomology and a boundary gauge projector.

[Paper 112 · scope and proofs](../../docs/papers/StateSum.md#p112)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check StateSum.triangle
#check StateSum.weight
#check StateSum.amplitude
#check StateSum.Z
#check StateSum.normalization
#check StateSum.untwisted
#check StateSum.Patch.expand
#check StateSum.Patch.transport
#check StateSum.Patch.unchanged
#check StateSum.boundary_weight
#check StateSum.local_move
#check StateSum.Patch.transported
#check StateSum.pachner
#check StateSum.Z_perm
#check StateSum.invariant
#check StateSum.stokes
#check StateSum.differential_holonomy
#check StateSum.gauge_stokes
#check StateSum.Z_gauge
#check StateSum.vertex_stokes
#check StateSum.vertex_closed
#check StateSum.pure_gauge
#check StateSum.Order.boundary_change
#check StateSum.Order.Z_reorder
#check StateSum.Z_rename
#check StateSum.Closed.rename
#check StateSum.closed_double
#check StateSum.closed_iff_flux
#check StateSum.Bistellar.flux_eq
#check StateSum.Bistellar.boundary_perm
#check StateSum.Bistellar.closed_iff
#check StateSum.Bistellar.presentation_eq
#check StateSum.Closed.rename_presentation_eq
#check StateSum.Order.flux_reorder
#check StateSum.Order.closed_reorder
#check StateSum.Order.Adjacent.involutive
#check StateSum.Order.closed_reorder_iff
#check StateSum.Presentation.respect
#check StateSum.Presentation.partition
#check StateSum.Presentation.ofClass
#check StateSum.Presentation.ofClass_apply
#check StateSum.Sphere.fields
#check StateSum.Sphere.count
#check StateSum.Sphere.closed
#check StateSum.Sphere.value
#check StateSum.Sphere.ofClass
#check StateSum.regrade
#check StateSum.Z_biequivalence
#check StateSum.Gauss.charge_read
#check StateSum.Gauss.charge_mul
#check StateSum.Gauss.covariance
#check StateSum.Gauss.selection
#check StateSum.Gauss.idempotent
#check StateSum.Gauss.physical
#check StateSum.Gauss.mem_range
#check StateSum.Z_opposite
#check StateSum.norm_Z_le
#check StateSum.Z_line
#check TwoCategory.Unitary.polar_gauge
#check TwoCategory.Unitary.exists_unitary
#check TwoCategory.Unitary.fourthEquiv
#check TwoCategory.Unitary.pentagon_unitary
#check TwoCategory.Unitary.comparison_unitary
#check TwoCategory.Unitary.reflected_coherence
