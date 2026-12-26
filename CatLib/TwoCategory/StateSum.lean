/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:22:42 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Incidence.SphereLinks
public import CatLib.TwoCategory.StateSum.Invariant
public import CatLib.TwoCategory.StateSum.Pivotal.Automatic
public import CatLib.TwoCategory.StateSum.Pivotal.Examples
public import CatLib.TwoCategory.StateSum.Pivotal.PivotalEquivalence
public import CatLib.TwoCategory.StateSum.Pivotal.PointedRibbon
public import CatLib.TwoCategory.StateSum.Pivotal.RibbonSpherical
public import CatLib.TwoCategory.StateSum.Pivotal.SplitLoop
public import CatLib.TwoCategory.StateSum.Pivotal.WeakMateCoherence
public import CatLib.TwoCategory.StateSum.Pointed.Cycles
public import CatLib.TwoCategory.StateSum.Pointed.Defect
public import CatLib.TwoCategory.StateSum.Pointed.Examples
public import CatLib.TwoCategory.StateSum.Pointed.Gauss
public import CatLib.TwoCategory.StateSum.Pointed.Swap
public import CatLib.TwoCategory.StateSum.Pointed.Transfer
public import CatLib.TwoCategory.StateSum.TenJ.Closure
public import CatLib.TwoCategory.StateSum.TenJ.Examples
public import CatLib.TwoCategory.StateSum.TenJ.Factorization
public import CatLib.TwoCategory.StateSum.TenJ.PentagonMaps
public import CatLib.TwoCategory.StateSum.TenJ.Representatives
public import CatLib.TwoCategory.StateSum.TenJ.RibbonPartition
public import CatLib.TwoCategory.StateSum.TenJ.ShortInverse
public import CatLib.TwoCategory.StateSum.TenJ.SimplexScale
public import CatLib.TwoCategory.StateSum.Unitary.Braided
public import CatLib.TwoCategory.StateSum.Unitary.Sewing

/-! # Higher traces, 10j symbols and four-dimensional state sums

For an oriented singular triangulation use `Gray.IsPrefusion.stateSum`.
For finite incidence data use `StateSum.TenJ.Geometry.partition`.
For an ordered presentation use `StateSum.Incidence.evaluate`. For a
finite group and fourth cohomology class use `StateSum.Presentation.ofClass`. See the [guide](StateSum.md) for
the scope of the constructions, moves, gauge symmetry and sewing.
-/
