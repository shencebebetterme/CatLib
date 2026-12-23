/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:17:01 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Factors
public import CatLib.FusionCategory.Composition.Refinement
public import CatLib.FusionCategory.Composition.Representations
public import CatLib.FusionCategory.Composition.Hopf

/-! # Natale, A Jordan–Hölder theorem for weakly group-theoretical fusion categories -/

open CatLib

-- §3. Definition 3.5 and Remark 3.6.
#check FusionSeries.factor_eq
#check FusionSeries.Step.rep
#check FusionSeries.centralizerEquivalence
#check FusionSeries.step_of_centralizer
#check FusionSeries.Composition.vec
#check FusionSeries.Composition.cons
#check FusionSeries.extension
#check FusionSeries.simple_grading
#check FusionSeries.exists_nilpotent
#check FusionSeries.exists_composition

-- §4. Comparison of the final Tannakian subcategories.
#check FusionSeries.simple_subcategories
#check FusionSeries.image_atom
#check FusionSeries.same_group
#check FusionSeries.functions_point
#check FusionSeries.regular_iso
#check FusionSeries.full_algebra_unique
#check FusionSeries.changeEquivalence
#check FusionSeries.same
#check FusionSeries.transport
#check LocalModules.disjoint_free
#check FusionSeries.induce
#check FusionSeries.prime_of_not_centralizing
#check FusionSeries.pair_group
#check FusionSeries.complement_dim
#check FusionSeries.complementEquivalence
#check FusionSeries.noncommuting
#check FusionSeries.twice
#check FusionSeries.interchange

-- Theorem 4.4.
#check FusionSeries.diamonds
#check FusionSeries.Path.strip
#check FusionSeries.Path.unique
#check FusionSeries.jordan_holder
#check FusionSeries.Composition.path
#check FusionSeries.Composition.unique
#check FusionSeries.Composition.length

-- §5. Morita invariants and the simple group case of Corollary 5.1.
#check FusionSeries.Composition.transfer
#check FusionSeries.Composition.morita
#check FusionSeries.Composition.factors_eq
#check FusionSeries.factors_morita
#check FusionSeries.length_morita
#check FusionSeries.factors_extension
#check FusionSeries.factors_equivariantization

-- Corollary 5.1. An arbitrary finite group and any choice of its composition series.
#check FusionSeries.GroupSeries.step
#check FusionSeries.simple_quotient
#check FusionSeries.group_series
#check FusionSeries.coarsen
#check FusionSeries.kernelGrading
#check FusionSeries.kernel_faithful
#check FusionSeries.kernel_component
#check FusionSeries.kernel_centers
#check FusionSeries.GroupSeries.refine
#check FusionSeries.GroupSeries.factors_extension
#check FusionSeries.GroupSeries.length_extension
#check FusionSeries.GroupSeries.factors_equivariantization
#check FusionSeries.GroupSeries.length_equivariantization

-- Corollary 5.3. Twisted graded spaces, Rep(G), and Morita equivalence.
#check FusionSeries.GroupSeries.of_dimension
#check FusionSeries.GroupSeries.twisted
#check FusionSeries.GroupSeries.groupTheoretical
#check FusionSeries.GroupSeries.of_representation
#check FusionSeries.GroupSeries.rep
#check FusionSeries.GroupSeries.morita
#check FusionSeries.groupFactors
#check FusionSeries.GroupSeries.factors_eq
#check FusionSeries.factors_rep
#check FusionSeries.factors_groupTheoretical
#check FusionSeries.groupFactors_morita

-- Corollary 5.2. Central function factors of a nilpotent semisimple Hopf algebra.
#check FiniteFunctions.mul_eval
#check FiniteFunctions.simple
#check FiniteModuleRep.GradingCenter.kills
#check FiniteModuleRep.GradingCenter.augmentation_ideal
#check FiniteModuleRep.GradingCenter.project_surjective
#check FiniteModuleRep.GradingCenter.project_kernel
#check FiniteModuleRep.GradingCenter.fiber_equivalence
#check FusionSeries.FunctionSeries.simple
#check FusionSeries.FunctionSeries.step
#check FusionSeries.order_quotient
#check FusionSeries.nilpotent_quotient
#check FusionSeries.quotient_centers
#check FusionSeries.hopf_series
#check FusionSeries.Composition.hopf
#check FusionSeries.Composition.hopf_nontrivial
