/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Boundary
public import CatLib.TwoCategory.Pointed.Examples
public import CatLib.TwoCategory.Pointed.Pattern
public import CatLib.TwoCategory.Pointed.Pentagon.Classification
public import CatLib.TwoCategory.Pointed.Pentagon.Coherence
public import CatLib.TwoCategory.Pointed.Pentagon.Fibres
public import CatLib.TwoCategory.Pointed.Pentagon.Inclusion
public import CatLib.TwoCategory.Pointed.Pentagon.Lift
public import CatLib.TwoCategory.Pointed.Pentagon.Normalization
public import CatLib.TwoCategory.Pointed.Pentagon.Subgroup
public import CatLib.TwoCategory.Pointed.Rep.Induction
public import CatLib.TwoCategory.Pointed.Rep.Morita
public import CatLib.TwoCategory.Pointed.Walls

/-! # Fiber 2-Functors and Tambara-Yamagami Fusion 2-Categories

Thibault D. Décoppet and Matthew Yu (2023). [Source](https://arxiv.org/abs/2306.08117)

Classify the scalar skeleton and lift subgroup data to simple sectors, walls and reduced Lagrangian algebras.

[Paper 104 · scope and proofs](../../docs/papers/PointedHigher.md#p104)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Pointed.Pentagon.pentagonator
#check Pointed.Pentagon.coherent_iff
#check Pointed.Pentagon.normalized_representative
#check Pointed.Pentagon.MonoidalBiequivalence.ofCoboundary
#check Pointed.Pentagon.classification
#check Pointed.Pentagon.classification_cochains
#check Pointed.Pentagon.gaugeClasses
#check Pointed.Pentagon.Trivialization.inclusionEquiv
#check Pointed.Pentagon.trivialization_iff
#check Pointed.Pentagon.subgroupClasses
#check Pointed.Rep.loops
#check Pointed.Rep.equivalent_iff_morita
#check Pointed.Rep.conjugate_morita_iff
#check Pointed.Rep.embedding
#check Pointed.Rep.locallyEquivalent
#check Pointed.Rep.reconstruction
#check Pointed.Boundary.inside
#check Pointed.Boundary.associative
#check Pointed.Boundary.sector
#check Pointed.Boundary.simple
#check Pointed.Boundary.rank
#check Pointed.Boundary.transport
#check Pointed.Boundary.condensate
#check Pointed.Boundary.lagrangian
#check Pointed.Binary.boundary
#check Pointed.Binary.boundary_iff
#check Pointed.Walls.lifts
#check Pointed.Walls.transport
#check Pointed.Walls.permutationWall
#check Pointed.Walls.permutation_transport
#check Pointed.Examples.diagonal_scalar
#check Pointed.Examples.simple_sectors
#check Pointed.Examples.ranks
#check Pointed.Examples.lagrangians
