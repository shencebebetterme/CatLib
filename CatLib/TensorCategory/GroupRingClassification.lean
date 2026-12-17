/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:28:28 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classification
public import CatLib.Models.GradedVec.Twist.Categorification

/-! # Categorifications of ℤ[G] (EGNO 4.10.3)

The based-ring map fixes the labels of the simple objects. Take their
multiplicity spaces and transport the associator, as in §2.6. The class of
the resulting cocycle is independent of the comparison maps because tensor
equivalence preserving all lines detects equality in H³.

Reconstruction works for any split realization, in any object universe.
The quotient uses the object universe of the graded vector space model.
-/

@[expose] public section
noncomputable section
namespace CatLib.Categorification
open CategoryTheory TwistedGradedVec
universe u v
variable {k G : Type u} [Field k] [Group G]
local notation "H³" => groupCohomology (trivialAssociatorCoefficients G kˣ) 3

/-- Existence of a label-preserving equivalence from a graded model. -/
theorem SemisimpleModel.exists_twistedGradedVec (M : SemisimpleModel.{v,u} (groupRingBased G) k)
    (split : IsSplit k M.C) :
    ∃ (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω), (model hω).Equivalent M := by
  let T := M.identification
  obtain ⟨ω, hω, E, lin, mon, e⟩ := PointedFusionCategory.reconstructWithLabels k
    split (SemisimpleMultitensorCategory.semisimple (k := k)) T.indices
    ⟨T.groupRingUnitIso⟩ (fun g h => ⟨(T.groupRingMulIso g h).symm⟩)
  exact ⟨ω, hω, E, lin, mon, fun g => ⟨E.functor.mapIso (modelLineIso hω g) ≪≫ (e g).some⟩⟩

/-- Realize a prescribed cohomology class by a cocycle, with the original group labels. -/
def groupRingModel (ξ : H³) : SemisimpleModel.{u+1,u} (groupRingBased G) k :=
  model (exists_associatorCocycle_of_class ξ).choose_spec.choose

/-- Changing the representative of the cohomology class preserves all labels. -/
theorem groupRingModel_equivalent_iff (ξ : H³) {ω : G → G → G → kˣ}
    (hω : IsAssociatorCocycle ω) :
    (groupRingModel ξ).Equivalent (model hω) ↔ ξ = hω.cohomologyClass := by
  unfold groupRingModel
  rw [model_equivalent_iff, (exists_associatorCocycle_of_class ξ).choose_spec.choose_spec]

/-- Two model categorifications are equivalent over the given basis exactly for equal classes. -/
theorem groupRingModel_injective (ξ η : H³) :
    (groupRingModel ξ).Equivalent (groupRingModel η) ↔ ξ = η := by
  exact (groupRingModel_equivalent_iff ξ
    (exists_associatorCocycle_of_class η).choose_spec.choose).trans
    (by rw [(exists_associatorCocycle_of_class η).choose_spec.choose_spec])

/-- Arbitrary-rank, split form of EGNO 4.10.3. Each given categorification
determines one and only one third cohomology class. -/
theorem SemisimpleModel.existsUnique_groupRingModel (M : SemisimpleModel.{v,u} (groupRingBased G) k)
    (split : IsSplit k M.C) :
    ∃! ξ : H³, (groupRingModel ξ).Equivalent M := by
  obtain ⟨ω, hω, e⟩ := M.exists_twistedGradedVec split
  refine ⟨hω.cohomologyClass, ((groupRingModel_equivalent_iff _ hω).mpr rfl).trans e, ?_⟩
  exact fun ξ h => (groupRingModel_equivalent_iff ξ hω).mp (h.trans e.symm)

/-- The quotient by k-linear tensor equivalence over the specified group basis. -/
abbrev GroupRingClasses (k G : Type u) [Field k] [Group G] :=
  Quotient (SemisimpleModel.equivalenceRel (groupRingBased G) k : Setoid (SemisimpleModel.{u+1,u} (groupRingBased G) k))

variable (k G) [IsAlgClosed k]

/-- EGNO 4.10.3. Categorifications of ℤ[G] with their labels fixed are in
bijection with H³(G,kˣ). G need not be finite. -/
def groupRingClassification : GroupRingClasses k G ≃ H³ := by
  refine (Equiv.ofBijective (fun ξ : H³ => (groupRingModel ξ).classOf) ⟨?_, ?_⟩).symm
  · intro ξ η eq
    exact (groupRingModel_injective ξ η).mp (Quotient.exact eq)
  · intro q
    obtain ⟨M, rfl⟩ := Quotient.exists_rep q
    obtain ⟨ξ, e, _⟩ := M.existsUnique_groupRingModel (split_of_isAlgClosed M.C k)
    exact ⟨ξ, Quotient.sound e⟩

/-- The inverse of the classification sends a class to its twisted graded model. -/
@[simp] theorem groupRingClassification_symm_apply (ξ : H³) :
    (groupRingClassification k G).symm ξ = (groupRingModel ξ).classOf := rfl

/-- On the categorification built from ω the invariant is precisely [ω]. -/
@[simp] theorem groupRingClassification_model {ω : G → G → G → kˣ}
    (hω : IsAssociatorCocycle ω) :
    groupRingClassification k G (model hω).classOf = hω.cohomologyClass := by
  rw [← Equiv.eq_symm_apply, groupRingClassification_symm_apply, eq_comm,
    SemisimpleModel.classOf_eq_iff, groupRingModel_equivalent_iff]

end CatLib.Categorification
