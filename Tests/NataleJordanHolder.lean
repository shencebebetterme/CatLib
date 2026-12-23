/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:17:02 +08:00
-/
module

import CatLib.FusionCategory.Composition.Factors
import CatLib.FusionCategory.Composition.Refinement
import CatLib.FusionCategory.Composition.Representations
import CatLib.FusionCategory.Composition.Hopf

/-! # Natale, A Jordan–Hölder theorem for weakly group-theoretical fusion categories -/

open CatLib

-- §3. Definition 3.5 and Remark 3.6.
#print axioms FusionSeries.factor_eq
#print axioms FusionSeries.Step.rep
#print axioms FusionSeries.centralizerEquivalence
#print axioms FusionSeries.step_of_centralizer
#print axioms FusionSeries.Composition.vec
#print axioms FusionSeries.Composition.cons
#print axioms FusionSeries.extension
#print axioms FusionSeries.simple_grading
#print axioms FusionSeries.exists_nilpotent
#print axioms FusionSeries.exists_composition

-- §4. Comparison of the final Tannakian subcategories.
#print axioms FusionSeries.simple_subcategories
#print axioms FusionSeries.image_atom
#print axioms FusionSeries.same_group
#print axioms FusionSeries.functions_point
#print axioms FusionSeries.regular_iso
#print axioms FusionSeries.full_algebra_unique
#print axioms FusionSeries.changeEquivalence
#print axioms FusionSeries.same
#print axioms FusionSeries.transport
#print axioms LocalModules.disjoint_free
#print axioms FusionSeries.induce
#print axioms FusionSeries.prime_of_not_centralizing
#print axioms FusionSeries.pair_group
#print axioms FusionSeries.complement_dim
#print axioms FusionSeries.complementEquivalence
#print axioms FusionSeries.noncommuting
#print axioms FusionSeries.twice
#print axioms FusionSeries.interchange

-- Theorem 4.4.
#print axioms FusionSeries.diamonds
#print axioms FusionSeries.Path.strip
#print axioms FusionSeries.Path.unique
#print axioms FusionSeries.jordan_holder
#print axioms FusionSeries.Composition.path
#print axioms FusionSeries.Composition.unique
#print axioms FusionSeries.Composition.length

-- §5. Morita invariants and the simple group case of Corollary 5.1.
#print axioms FusionSeries.Composition.transfer
#print axioms FusionSeries.Composition.morita
#print axioms FusionSeries.Composition.factors_eq
#print axioms FusionSeries.factors_morita
#print axioms FusionSeries.length_morita
#print axioms FusionSeries.factors_extension
#print axioms FusionSeries.factors_equivariantization

-- Corollary 5.1. An arbitrary finite group and any choice of its composition series.
#print axioms FusionSeries.GroupSeries.step
#print axioms FusionSeries.simple_quotient
#print axioms FusionSeries.group_series
#print axioms FusionSeries.coarsen
#print axioms FusionSeries.kernelGrading
#print axioms FusionSeries.kernel_faithful
#print axioms FusionSeries.kernel_component
#print axioms FusionSeries.kernel_centers
#print axioms FusionSeries.GroupSeries.refine
#print axioms FusionSeries.GroupSeries.factors_extension
#print axioms FusionSeries.GroupSeries.length_extension
#print axioms FusionSeries.GroupSeries.factors_equivariantization
#print axioms FusionSeries.GroupSeries.length_equivariantization

-- Corollary 5.3. Twisted graded spaces, Rep(G), and Morita equivalence.
#print axioms FusionSeries.GroupSeries.of_dimension
#print axioms FusionSeries.GroupSeries.twisted
#print axioms FusionSeries.GroupSeries.groupTheoretical
#print axioms FusionSeries.GroupSeries.of_representation
#print axioms FusionSeries.GroupSeries.rep
#print axioms FusionSeries.GroupSeries.morita
#print axioms FusionSeries.groupFactors
#print axioms FusionSeries.GroupSeries.factors_eq
#print axioms FusionSeries.factors_rep
#print axioms FusionSeries.factors_groupTheoretical
#print axioms FusionSeries.groupFactors_morita

-- Corollary 5.2. Central function factors of a nilpotent semisimple Hopf algebra.
#print axioms FiniteFunctions.mul_eval
#print axioms FiniteFunctions.simple
#print axioms FiniteModuleRep.GradingCenter.kills
#print axioms FiniteModuleRep.GradingCenter.augmentation_ideal
#print axioms FiniteModuleRep.GradingCenter.project_surjective
#print axioms FiniteModuleRep.GradingCenter.project_kernel
#print axioms FiniteModuleRep.GradingCenter.fiber_equivalence
#print axioms FusionSeries.FunctionSeries.simple
#print axioms FusionSeries.FunctionSeries.step
#print axioms FusionSeries.order_quotient
#print axioms FusionSeries.nilpotent_quotient
#print axioms FusionSeries.quotient_centers
#print axioms FusionSeries.hopf_series
#print axioms FusionSeries.Composition.hopf
#print axioms FusionSeries.Composition.hopf_nontrivial
