/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Incidence.Labels
public import CatLib.TwoCategory.StateSum.Incidence.Realization
public import CatLib.TwoCategory.StateSum.Pointed.Pairing
public import CatLib.TwoCategory.StateSum.TenJ.Arc
public import CatLib.TwoCategory.StateSum.TenJ.Colors
public import CatLib.TwoCategory.StateSum.TenJ.Double
public import CatLib.TwoCategory.StateSum.TenJ.Duality
public import CatLib.TwoCategory.StateSum.TenJ.Examples
public import CatLib.TwoCategory.StateSum.TenJ.Expansion
public import CatLib.TwoCategory.StateSum.TenJ.Face
public import CatLib.TwoCategory.StateSum.TenJ.Front
public import CatLib.TwoCategory.StateSum.TenJ.Global
public import CatLib.TwoCategory.StateSum.TenJ.Module
public import CatLib.TwoCategory.StateSum.TenJ.Partition
public import CatLib.TwoCategory.StateSum.TenJ.Pentagon
public import CatLib.TwoCategory.StateSum.TenJ.Product
public import CatLib.TwoCategory.StateSum.TenJ.RankOne
public import CatLib.TwoCategory.StateSum.TenJ.Spherical
public import CatLib.TwoCategory.StateSum.TenJ.Symbol

/-! # Spherical 2-categories and 4-manifold invariants

Marco Mackaay (1998). [Source](https://arxiv.org/abs/math/9805030)

Construct the two 10j tensors, trace-dual contraction and normalized sum on fixed incidence data using Douglas–Reutter’s formulation.

[Paper 111 · scope and proofs](../../docs/papers/StateSum.md#p111)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check StateSum.TenJ.Simplex.exchange
#check StateSum.TenJ.Simplex.circuit_eq_refl_iff
#check StateSum.TenJ.Simplex.zPos_apply
#check StateSum.TenJ.Simplex.zNeg_apply
#check StateSum.TenJ.Simplex.zPos_rotate
#check StateSum.TenJ.Simplex.form_pos
#check StateSum.TenJ.Simplex.form_neg
#check StateSum.TenJ.module_circuit
#check StateSum.TenJ.module_zPos
#check StateSum.TenJ.module_zNeg
#check StateSum.TenJ.resolve_cup
#check StateSum.TenJ.resolve_flip_cup
#check StateSum.TenJ.productCup_eq_sum
#check StateSum.TenJ.Network.action_apply
#check StateSum.TenJ.Network.value_eq_sum
#check StateSum.TenJ.Tetra.perfect
#check StateSum.TenJ.Tetra.copairing
#check StateSum.TenJ.Network.frontValue_eq_sum
#check StateSum.TenJ.Simplex.form_back
#check StateSum.TenJ.Network.amplitude_eq_sum
#check StateSum.TenJ.Simplex.double_apply
#check StateSum.TenJ.Edge.of_eq_iff
#check StateSum.TenJ.Edge.count_pos
#check StateSum.TenJ.Edge.weight_ne_zero
#check StateSum.TenJ.Edge.weighted_spheres
#check StateSum.TenJ.colorFintype
#check StateSum.TenJ.Geometry.network
#check StateSum.TenJ.Geometry.weight_ne_zero
#check StateSum.TenJ.Geometry.term_eq_zero_iff
#check StateSum.TenJ.Geometry.partition
#check StateSum.TenJ.Geometry.partition_factor
#check StateSum.TenJ.Geometry.partition_expansion
#check StateSum.TenJ.Edge.component_bijective
#check StateSum.TenJ.Edge.count_one
#check StateSum.TenJ.Edge.weight_rank_one
#check StateSum.TenJ.Geometry.partition_unit_dimensions
#check StateSum.TenJ.partition_empty
#check StateSum.TenJ.Double.partition_eq
#check CatLib.CyclicTrace.perfect
#check CatLib.CyclicTrace.copairing_congr
#check StateSum.Incidence.cardinal
#check StateSum.Incidence.pairing
#check StateSum.Incidence.paired
#check StateSum.Incidence.top
#check StateSum.Incidence.ordered
#check StateSum.Incidence.match_wall
#check StateSum.Incidence.pairing_unique
#check StateSum.Incidence.match_face
#check StateSum.Incidence.geometry
#check StateSum.Incidence.slots_count
#check StateSum.Incidence.sphere_counts
#check StateSum.Incidence.evaluate
