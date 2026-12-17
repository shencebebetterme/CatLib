/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:37:48 +08:00
-/
import CatLib.FusionCategory.Grading.DoubleCoset
import CatLib.Models.GradedVec.DoubleCosets

/-! # Double-coset series and full products -/

open CatLib CatLib.DoubleCosetSupport CatLib.DoubleCosetGrading

-- Definitions 3.1 and 3.3, Proposition 3.5.
#print axioms DoubleCosetGrading
#print axioms Faithful
#print axioms FullProducts
#print axioms FullProducts.faithful
#print axioms series_le
#print axioms FullProducts.series_eq
#print axioms upper_bound
#print axioms FullProducts.nilpotent_iff
#print axioms neutral_terminates_iff
#print axioms fusion_upper_bound
#print axioms FullProducts.fusion_nilpotent_iff

-- Distinguishing component products from products of simples.
#print axioms coarsen_faithful
#print axioms GradedVec.doubleCosetGrading_faithful
#print axioms S3.different
#print axioms S3.labels
#print axioms S3.square_support
#print axioms S3.not_subnormal
#print axioms GradedVec.point_stabilizer_example

-- Lemma 3.6 and Proposition 3.7.
#print axioms correspondence
#print axioms Closed.adjoint_le_iff
#print axioms subgroup_series
#print axioms trivial_iff
#print axioms nilpotent_iff_subnormal

-- Remark 4.2.
#print axioms quotientGrading
#print axioms quotient_surjective
