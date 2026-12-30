/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:24:27 +08:00
-/
import CatLib.FusionCategory.Grading.CentralUnitDegrees

/-! # Quadratic reduction with and without a universal grading -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.PointedBraiding CatLib.FusionCenter
open scoped Classical
attribute [local instance] FusionCenter.centerRigid CentralEnd.finiteTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

section
variable {k G : Type*} [Field k] [CommGroup G] [Finite G]
  (Q : PreMetricForm k G) (H : Subgroup G)

example : Q.perp (Q.perp H) = H ⊔ Q.radical := Q.perp_perp_eq_sup H

example (i : Q.IsIsotropic H) : i.reduction.IsMetric ↔ Q.radical ≤ H :=
  i.reduction_isMetric_iff

example (i : Q.IsIsotropic H) : Q.IsMetric ↔ i.reduction.IsMetric ∧ Disjoint Q.radical H :=
  i.isMetric_iff

end

section
variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteTensorCategory k C]

example :
    letI := finiteUnits k (Center C)
    letI := innerKernelCommGroup k C
    letI := finite_innerKernel k C
    (fusionForm k (Center C)).IsMetric ↔ Function.Injective (unitRestriction k C) ∧
      (fixedInnerForm (hasScalarEnd_unit k (C := Center C))).IsMetric := by
  let := finiteUnits k (Center C)
  exact central_metric_iff (hasScalarEnd_unit k (C := Center C))

end

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  {G : Type*} [Group G] {γ : FusionGrading k C G} (h : γ.IsUniversal)
include h

example : Function.Injective (unitRestriction k C) ↔ Function.Surjective γ.centralDegree := by
  let := h.finite_abelianization
  exact h.unitRestriction_injective_iff

example : (unitRestriction k C).flip.ker = γ.centralDegree.ker := by
  let := h.finite_abelianization
  exact h.unitRestriction_flip_ker

end

#print axioms CatLib.PreMetricForm.perp_perp_eq_sup
#print axioms CatLib.FusionCenter.reductionEquiv
#print axioms CatLib.FusionCenter.fixedInnerForm_apply
#print axioms CatLib.FusionGrading.IsUniversal.metric_central_units_iff
