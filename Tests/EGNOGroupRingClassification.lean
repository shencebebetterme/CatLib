/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:30:14 +08:00
-/
import CatLib.TensorCategory.GroupRingClassification

/-! EGNO 4.10.3–4. Keep the marking for the classification, then forget it. -/

open CatLib CategoryTheory CatLib.Categorification
noncomputable section
universe u v
variable {k G : Type u} [Field k] [Group G]
local notation "H³" => groupCohomology (trivialAssociatorCoefficients G kˣ) 3

example (M : SemisimpleModel.{v,u} (groupRingBased G) k) (split : IsSplit k M.C) :
    ∃! ξ : H³, (groupRingModel ξ).Equivalent M :=
  M.existsUnique_groupRingModel split

example [IsAlgClosed k] :
    GroupRingClasses k (ULift.{u} (Multiplicative ℤ)) ≃
      groupCohomology (trivialAssociatorCoefficients (ULift.{u} (Multiplicative ℤ)) kˣ) 3 :=
  groupRingClassification k (ULift.{u} (Multiplicative ℤ))

variable {ω η : G → G → G → kˣ} (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)

example [IsAlgClosed k] :
    groupRingClassification k G (TwistedGradedVec.model hω).classOf = hω.cohomologyClass :=
  groupRingClassification_model k G hω

example : (TwistedGradedVec.model hω).classOf = (TwistedGradedVec.model hη).classOf ↔
    hω.cohomologyClass = hη.cohomologyClass :=
  (SemisimpleModel.classOf_eq_iff _ _).trans (TwistedGradedVec.model_equivalent_iff hω hη)

example : (∃ E : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη,
    E.functor.Linear k ∧ Nonempty E.functor.Monoidal) ↔ hω.outerOrbit = hη.outerOrbit :=
  TwistedGradedVec.equivalent_iff_outerOrbit hω hη

#print axioms CatLib.Categorification.SemisimpleModel.equivalenceRel
#print axioms CatLib.TwistedGradedVec.categorification
#print axioms CatLib.TwistedGradedVec.categorification_basis
#print axioms CatLib.TwistedGradedVec.model_equivalent_iff
#print axioms CatLib.TwistedGradedVec.equivalent_iff_outerOrbit
#print axioms CatLib.Categorification.SemisimpleModel.exists_twistedGradedVec
#print axioms CatLib.Categorification.groupRingModel_injective
#print axioms CatLib.Categorification.SemisimpleModel.existsUnique_groupRingModel
#print axioms CatLib.Categorification.groupRingClassification
#print axioms CatLib.Categorification.groupRingClassification_symm_apply
#print axioms CatLib.Categorification.groupRingClassification_model
