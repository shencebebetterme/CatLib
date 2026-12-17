/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:57:56 +08:00
-/
import CatLib.Models.GradedVec.Twist.PointedCenter

/-! # Third Cohomology and Fusion Categories

Alexei Davydov and Darren Simmons, [arXiv:1704.02401v2](https://arxiv.org/abs/1704.02401v2).
-/

open CatLib

-- Proposition 2.2.1 and equation (7).
#print axioms FusionCenter.invertible_iff
#print axioms CentralLine
#print axioms CentralLine.obj
#print axioms CentralLine.acts
#print axioms CentralLine.invertible
#print axioms CentralLine.eq_of_iso
#print axioms CentralLine.exists_of_invertible
#print axioms CentralLine.mulEquiv
#print axioms CentralLine.z_mul
#print axioms CentralLine.c_mul

-- Remark 2.2.2 and Corollary 2.2.3.
#print axioms CentralLine.degree
#print axioms CentralLine.mem_range
#print axioms CentralLine.kernelEquiv
#print axioms CentralLine.card_units
#print axioms CentralLine.card_units_mul_index
#print axioms IsSoft
#print axioms CentralLine.full_range_iff
#print axioms CentralLine.pointed_iff

-- Lemma 2.2.4 and Theorem 2.2.5 in the twisted-center presentation.
#print axioms alternatingForms
#print axioms alt₃_formula
#print axioms IsAssociatorCocycle.soft_iff
#print axioms IsAssociatorCocycle.alternating_congr
#print axioms ScalarH3.alternation
#print axioms ScalarH3.alternation_class
#print axioms ScalarH3.mem_soft
#print axioms ScalarH3.exists_lift
#print axioms ScalarH3.alternation_surjective
#print axioms ScalarH3.mem_soft_iff_pointed
#print axioms ScalarH3.quotientEquiv
