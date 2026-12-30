/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:50:09 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.UnitIsometry
public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.TensorCategory.Module.ExactCenterMorita
public import CatLib.TensorCategory.Center.Finite

/-! # The pre-metric group of central invertibles is Morita invariant

For finite tensor categories over an arbitrary field,
categorical Morita equivalence preserves the quadratic form of the
invertible objects in the center. This also identifies its radical
together with the sign character. No spherical structure is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory PointedBraiding
attribute [local instance] FusionCenter.centerRigid CentralEnd.finiteTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u v
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [FiniteTensorCategory k C] [FiniteTensorCategory k D]

/-- Invertible objects in the center are Morita invariants over every field. -/
theorem AreCategoricallyMoritaEquivalent.centralUnits
    (h : AreCategoricallyMoritaEquivalent.{u,v} k C D) :
    Nonempty ((Skeleton (Center C))ˣ ≃* (Skeleton (Center D))ˣ) := by
  obtain ⟨E⟩ := h.equivalentCentersOfFiniteTensor.nonempty_linearBraidedEquivalence
  exact ⟨Units.mapEquiv (Skeleton.mulEquiv E.equiv)⟩

local notation "Q" => fusionForm k (Center C)
local notation "R" => fusionForm k (Center D)

namespace HaveEquivalentCenters

theorem central_isometry (h : HaveEquivalentCenters k C D) :
    letI := finiteUnits k (Center C)
    letI := finiteUnits k (Center D)
    Nonempty ((Q).asQuadraticMap.IsometryEquiv (R).asQuadraticMap) := by
  obtain ⟨E⟩ := h.nonempty_linearBraidedEquivalence
  exact ⟨E.invertibleIsometry⟩

theorem central_metric_iff (h : HaveEquivalentCenters k C D) :
    letI := finiteUnits k (Center C)
    letI := finiteUnits k (Center D)
    (Q).IsMetric ↔ (R).IsMetric := by
  obtain ⟨E⟩ := h.nonempty_linearBraidedEquivalence
  exact E.invertible_metric_iff

theorem central_radical (h : HaveEquivalentCenters k C D) :
    letI := finiteUnits k (Center C)
    letI := finiteUnits k (Center D)
    ∃ e : (Q).radical ≃* (R).radical, ∀ x,
      (R).radicalCharacter (e x) = (Q).radicalCharacter x := by
  let := finiteUnits k (Center C)
  let := finiteUnits k (Center D)
  obtain ⟨e, eq⟩ := ((Q).isometry_iff (R)).mp h.central_isometry
  exact ⟨PreMetricForm.radicalEquiv («Q» := Q) («R» := R) e eq,
    PreMetricForm.radicalEquiv_character («Q» := Q) («R» := R) e eq⟩

end HaveEquivalentCenters

/-- The full pre-metric group on the invertible objects of the center is
invariant under categorical Morita equivalence, in every characteristic. -/
theorem AreCategoricallyMoritaEquivalent.central_isometry
    (h : AreCategoricallyMoritaEquivalent.{u,v} k C D) :
    letI := finiteUnits k (Center C)
    letI := finiteUnits k (Center D)
    Nonempty ((Q).asQuadraticMap.IsometryEquiv (R).asQuadraticMap) :=
  h.equivalentCentersOfFiniteTensor.central_isometry

end CatLib
