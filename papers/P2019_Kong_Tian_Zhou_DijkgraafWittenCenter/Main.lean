/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Binary
public import CatLib.TwoCategory.Pointed.Double
public import CatLib.TwoCategory.Pointed.Examples
public import CatLib.TwoCategory.Pointed.LinearAlgebra
public import CatLib.TwoCategory.Pointed.Orbit
public import CatLib.TwoCategory.Pointed.Pattern
public import CatLib.TwoCategory.Pointed.Symmetric
public import CatLib.TwoCategory.Pointed.Transgression
public import CatLib.TwoCategory.Pointed.Unitary

/-! # The center of monoidal 2-categories in 3+1D Dijkgraaf-Witten Theory

Liang Kong, Yin Tian and Shan Zhou (2019). [Source](https://arxiv.org/abs/1905.04644)

Transgress the pentagonator, construct centralizer blocks and decide the Klein stabilizer test.

[Paper 103 · scope and proofs](../../docs/papers/PointedHigher.md#p103)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Pointed.loop
#check Pointed.loop_cocycle
#check Pointed.loop_coboundary
#check Pointed.transgress_apply
#check Pointed.transgress_cocycle
#check Pointed.transgress_normalized
#check Pointed.transgress_gauge
#check Pointed.onClasses_apply
#check Pointed.torus_cocycle
#check Pointed.mapFour_torus
#check Pointed.HigherDouble
#check Pointed.evaluate
#check Pointed.coefficient_equivalence
#check Pointed.line_equivalence
#check Pointed.lineClassification
#check Pointed.stabilizer_iff
#check Pointed.orbit_iff
#check Pointed.Orbit.prism
#check Pointed.Orbit.coherent_induce
#check Pointed.Orbit.restrict_induce
#check Pointed.Orbit.gauge_iff
#check Pointed.Orbit.classification
#check Pointed.Binary.cup_cocycle
#check Pointed.Binary.twist_nontrivial
#check Pointed.Binary.phase_nontrivial
#check Pointed.Binary.closed_form
#check Pointed.Binary.class_ne_zero
#check Pointed.Binary.stabilizers
#check Pointed.Binary.table
#check Pointed.Symmetric.table
#check Pointed.Symmetric.orders
#check Pointed.Examples.cyclicDouble
#check Pointed.Examples.kleinDouble
#check Pointed.Examples.permutationDouble
#check Pointed.FluxAlgebra.modular
#check Pointed.FluxAlgebra.algebra
#check Pointed.FluxAlgebra.connected
#check Pointed.FluxAlgebra.braiding
#check Pointed.FluxAlgebra.identification
#check Pointed.FluxAlgebra.separable
#check Pointed.FluxAlgebra.nondegenerate
#check Pointed.FluxAlgebra.loopsVec
#check Pointed.FluxAlgebra.biequivalence_iff
