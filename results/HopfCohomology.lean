/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:47:21 +08:00
-/
module

public import CatLib.HopfAlgebra.Cohomology.Taft

/-! # Yoneda products and finite cohomology of Hopf algebras

For any bialgebra the multiplication on the cohomology algebra has the
graded sign rule. Tensoring with a module produces graded central classes
among its self-extensions. We use the full module category in all degrees.

The finite generation statements give both finite type for the cohomology
algebra and a finite family of generators of self-extensions over it, for
every finite-dimensional coefficient module. They apply to semisimple
algebras, the indicated cocommutative case, and Hopf algebras admitting
a two-step periodic projective resolution as below. Examples include
cyclic group algebras in modular characteristic and Taft algebras.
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
#check HopfCohomology.of_cocomm_charZero
#check YonedaAlgebra.TwoStep.divide
#check HopfCohomology.of_periodic
#check HopfCohomology.of_principal
#check HopfCohomology.of_monogenic
#check HopfCohomology.of_cyclic
#check HopfCohomology.of_taft
