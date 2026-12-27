/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Quotient
public import CatLib.TensorCategory.Pivotal.ProjectedUnit

/-! # Spherical categories

John W. Barrett and Bruce W. Westbury (1998). [Source](https://arxiv.org/abs/hep-th/9310164v2)

Construct the spherical quotient by negligible morphisms and prove nondegeneracy of its trace over a field.

[Paper 48 · scope and proofs](../../docs/papers/Foundations.md#p48)
-/

open CategoryTheory CatLib

-- Transport the tensor, then descend the pivot and check the resulting trace.
#check TensorStable.quotientMonoidal
#check TensorStable.projectMonoidal
#check TensorStable.quotientRigid
#check TensorStable.projectPivot_trace
#check TensorStable.projectPivot_spherical
#check PivotalStructure.trace_tensorStable
#check PivotalStructure.sphericalQuotient
#check PivotalStructure.sphericalQuotient_nondegenerate
-- The scalar unit and finite Hom spaces descend, and both radicals vanish.
#check CategoryTheory.IsAdditiveSpherical.negligible_quotient
