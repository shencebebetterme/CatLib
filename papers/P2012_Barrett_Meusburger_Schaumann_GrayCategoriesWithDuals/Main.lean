/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Additive
public import CatLib.TwoCategory.StateSum.Pivotal.Amplitude
public import CatLib.TwoCategory.StateSum.Pivotal.Bending
public import CatLib.TwoCategory.StateSum.Pivotal.Caps
public import CatLib.TwoCategory.StateSum.Pivotal.Composition
public import CatLib.TwoCategory.StateSum.Pivotal.Delooping
public import CatLib.TwoCategory.StateSum.Pivotal.Examples
public import CatLib.TwoCategory.StateSum.Pivotal.Front
public import CatLib.TwoCategory.StateSum.Pivotal.Horizontal
public import CatLib.TwoCategory.StateSum.Pivotal.Pairing
public import CatLib.TwoCategory.StateSum.Pivotal.Planar
public import CatLib.TwoCategory.StateSum.Pivotal.Surface

/-! # Gray categories with duals and their diagrams

John W. Barrett, Catherine Meusburger and Gregor Schaumann (2012). [Source](https://arxiv.org/abs/1211.0529)

Prove cyclicity, perfect trace pairings and tests for agreement of four diagram closures.

[Paper 109 · scope and proofs](../../docs/papers/StateSum.md#p109)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check StateSum.Ambi.cup
#check StateSum.Ambi.cap
#check StateSum.Ambi.sew
#check StateSum.Ambi.exists_return
#check StateSum.Planar.hasAdjoints
#check StateSum.Planar.cyclic_left
#check StateSum.Planar.cyclic_right
#check StateSum.Planar.radical
#check StateSum.Ambi.Comparison.left
#check StateSum.Ambi.comp_left
#check StateSum.Ambi.map_left
#check StateSum.Compatible.rotate
#check StateSum.bend_isEquivalence
#check StateSum.Planar.front_apply
#check StateSum.Planar.radical_front
#check StateSum.Planar.dimension_ne_zero
#check StateSum.Planar.sphere_ne_zero
#check StateSum.Surface.spherical_iff
#check StateSum.Surface.trace_back
#check StateSum.Surface.radical
#check StateSum.Surface.fourClosures_iff
#check StateSum.Surface.cap_iterated
#check StateSum.Surface.evaluate_target
#check StateSum.Surface.cut
#check StateSum.Surface.dim_comp
#check StateSum.Surface.dim_comp_right
#check StateSum.Surface.dim_additive
#check StateSum.Surface.dim_fusion
#check StateSum.deloop_trace_iff
#check StateSum.Skeleton.fourClosures
#check StateSum.Skeleton.closed_iff_cocycle
#check StateSum.Skeleton.Z_eq_network
