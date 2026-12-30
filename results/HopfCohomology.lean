/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:47:21 +08:00
-/
module

public import CatLib.HopfAlgebra.Cohomology.Taft
public import CatLib.HopfAlgebra.Cohomology.Cocommutative
public import CatLib.HopfAlgebra.Cohomology.QuantumLinear
public import CatLib.HopfAlgebra.Cohomology.TensorProduct
public import CatLib.HopfAlgebra.Cohomology.AbelianGroup

/-! # Yoneda products and finite cohomology of Hopf algebras

For any bialgebra the multiplication on the cohomology algebra has the
graded sign rule. Tensoring with a module produces graded central classes
among its self-extensions. We use the full module category in all degrees.

The finite generation statements give both finite type for the cohomology
algebra and a finite family of generators of self-extensions over it, for
every finite-dimensional coefficient module. They apply to semisimple
algebras, all finite-dimensional cocommutative Hopf algebras over any
field, and Hopf algebras admitting
a two-step periodic projective resolution as below. Examples include
Taft algebras and the group algebras below.

Several periods can act together even if the middle objects of individual
periods are not projective. A graded ascending chain argument gives finite
generation when the process of tensoring with both middle objects terminates
in projective modules. This works for every finite abelian group in every
characteristic. More generally, averaging over the kernel of an abelian
quotient only requires the order of that kernel to be nonzero in the field.
-/

open CatLib

/-! ## Graded interchange and centrality -/
#check YonedaAlgebra.interchange
#check HopfCohomology.extAction_mul_of
#check HopfCohomology.graded_commutative
#check HopfCohomology.even_central

/-! ## Finite generation with coefficients -/
#check HopfCohomology.FiniteGeneration.finiteType
#check HopfCohomology.FiniteGeneration.exists_generators
#check HopfCohomology.of_semisimple
#check HopfCohomology.of_cocomm
#check HopfCohomology.hasFiniteCohomology_of_isCocomm
#check HopfCohomology.HasFiniteCohomology.finiteGeneration
#check HopfCohomology.of_isCocomm
#check HopfCohomology.of_cocomm_charZero
#check YonedaAlgebra.TwoStep.divide
#check HopfCohomology.of_periodic
#check HopfCohomology.of_principal
#check HopfCohomology.of_monogenic
#check HopfCohomology.of_cyclic
#check HopfCohomology.of_taft

/-! ## Tensor products of periods and finite groups -/
#check GradedChain.acc_of_image
#check YonedaAlgebra.TwoStep.acc
#check HopfCohomology.Resolves
#check HopfCohomology.of_periods
#check HopfCohomology.of_commGroup
#check HopfCohomology.of_abelian_quotient
#check HopfCohomology.of_commutator

/-! ## Tensor products of Hopf algebras

The finite family criterion is closed under tensor products. In particular
one may take any finite number of Taft factors, with independent orders
and roots of unity, and combine these with monogenic factors.
-/
#check ModuleRep.Diagonal.projective_exterior
#check HopfCohomology.HasTensorPeriods.of_periodic
#check HopfCohomology.HasTensorPeriods.of_taft
#check HopfCohomology.HasTensorPeriods.of_monogenic
#check HopfCohomology.HasTensorPeriods.of_abelian_quotient
#check HopfCohomology.HasTensorPeriods.tensor
#check HopfCohomology.HasTensorPeriods.finiteGeneration

/-! ## Pointed Hopf algebras

Over algebraically closed fields of characteristic zero and finite abelian
groups of order prime to every prime below eleven, the first layer has a
Cartan basis. For quantum linear spaces this gives finite generation in all
ranks with arbitrary linking parameters. In the presence of an edge the
reduction still requires the leading Serre bases and power identities
specified by `PositivePBW`.
-/
#check HopfCohomology.Pointed.exists_cartan_firstLayer
#check HopfCohomology.Pointed.CartanTypeDatum.finrank_nullQuotient
#check HopfCohomology.Pointed.finrank_nullQuotient_of_constant
#check HopfCohomology.Pointed.SkewFamily.IsMaximal.exists_gradedDual
#check HopfCohomology.Pointed.CartanTypeDatum.PositivePBW
#check HopfCohomology.Pointed.CartanTypeDatum.positivePBW_of_isQuantumLinear
#check HopfCohomology.of_pointed_of_rootPresentations
#check HopfCohomology.of_pointed_of_positivePBW
#check HopfCohomology.of_quantumLinear
#check HopfCohomology.of_pointed_quantumLinear
