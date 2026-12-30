/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:48:25 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.UnitForm
public import CatLib.GroupTheory.PreMetricRadical
public import CatLib.GroupTheory.PointedPicard
public import CatLib.TensorCategory.Extension.InvertibleCoefficients
public import CatLib.Algebra.QuadraticForm.MetricGroup

/-! # Isometry of invertible groups under braided equivalence

In a braided finite tensor category the action on invertible classes
preserves the self-braiding form and its radical, without any
pointedness or semisimplicity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PointedBraiding
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D : Type*}
  [Category* C] [Category* D] [FiniteTensorCategory k C] [FiniteTensorCategory k D]
  [BraidedCategory C] [BraidedCategory D]

namespace LinearBraidedEquivalence
variable (E : LinearBraidedEquivalence k C D)
local notation "T" => Units.mapEquiv (Skeleton.mulEquiv E.equiv)

/-- The induced map on the actual groups of invertible classes preserves
the quadratic values. -/
theorem raw_units (x : (Skeleton C)ˣ) : raw k D ((T) x) = raw k C x :=
  raw_map E.equiv.functor x

/-- The induced isometry, in additive coordinates. -/
def invertibleIsometry :
    letI := finiteUnits k C
    letI := finiteUnits k D
    (fusionForm k C).asQuadraticMap.IsometryEquiv (fusionForm k D).asQuadraticMap :=
  letI := finiteUnits k C
  letI := finiteUnits k D
  ⟨(T).toAdditive.toIntLinearEquiv,
    fun x => Additive.toMul.injective (E.raw_units x.toMul)⟩

/-- The induced isomorphism of the radicals of the invertible groups. -/
def invertibleRadicalEquiv :
    letI := finiteUnits k C
    letI := finiteUnits k D
    (fusionForm k C).radical ≃* (fusionForm k D).radical :=
  letI := finiteUnits k C
  letI := finiteUnits k D
  PreMetricForm.radicalEquiv (Q := fusionForm k C) (R := fusionForm k D) (T) E.raw_units

theorem invertibleRadicalEquiv_character :
    letI := finiteUnits k C
    letI := finiteUnits k D
    ∀ x, (fusionForm k D).radicalCharacter (E.invertibleRadicalEquiv x) =
      (fusionForm k C).radicalCharacter x :=
  letI := finiteUnits k C
  letI := finiteUnits k D
  PreMetricForm.radicalEquiv_character (Q := fusionForm k C) (R := fusionForm k D)
    (T) E.raw_units

include E in
theorem invertible_metric_iff :
    letI := finiteUnits k C
    letI := finiteUnits k D
    (fusionForm k C).IsMetric ↔ (fusionForm k D).IsMetric :=
  letI := finiteUnits k C
  letI := finiteUnits k D
  PreMetricForm.isMetric_iff_of_isometry (Q := fusionForm k C) (R := fusionForm k D) (T) E.raw_units

end LinearBraidedEquivalence

namespace BraidedAutEquivClass

variable (k C) in
/-- The action on invertibles factors through the orthogonal group. -/
def orthogonalAction : BraidedAutEquivClass k C →* PointedPicard.orthogonal (raw k C) :=
  (invertibleAction k C).codRestrict _ (by
    intro a
    exact Quotient.inductionOn a fun E => E.raw_units)

@[simp] theorem orthogonalAction_of (E : LinearBraidedEquivalence k C C) :
    (orthogonalAction k C (of E)).val = Units.mapEquiv (Skeleton.mulEquiv E.equiv) := rfl

end BraidedAutEquivClass
end CatLib
