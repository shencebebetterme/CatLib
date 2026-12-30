/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:44:14 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.InvertibleSubgroup
public import CatLib.FusionCategory.Pointed.UnitForm
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.GroupTheory.PreMetricRadical

/-! # Invertibles of the centralizer and the radical of the self-braiding form

The inclusion of the Müger centralizer of the maximal pointed subcategory
identifies its group of invertibles with the radical of the polarization.
This gives a criterion for the pointed subcategory to split off.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory PointedBraiding
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "P" => invertibles k C

/-- It suffices to centralize the representatives of the invertible classes. -/
theorem mem_pointed_centralizer_iff (X : C) :
    (P).centralizer.property X ↔ ∀ y : (Skeleton C)ˣ, Centralizes X (rep y) := by
  rw [centralizer, centralizerClasses_property, invertibles_property, pointedSubcategory,
    braidedCentralizer_tensorSerreClosure (k := k)]
  constructor
  · exact fun h y => h (rep y) (invertible y)
  · exact fun h Y a => (h a.classOf).of_iso_right (fromSkeletonToSkeletonIso Y)

theorem pointed_centralizer_units :
    letI := finiteUnits k C
    (P).centralizer.unitSubgroup = (fusionForm k C).radical := by
  let := finiteUnits k C
  ext x
  rw [mem_unitSubgroup, mem_pointed_centralizer_iff k, PreMetricForm.mem_radical]
  exact forall_congr' fun y => centralizes_rep_iff k C x y

/-- The isomorphism is induced by the actual subcategory inclusion. -/
def pointedCentralizerUnitsEquiv :
    letI := finiteUnits k C
    (Skeleton (P).centralizer.Category)ˣ ≃* (fusionForm k C).radical :=
  letI := finiteUnits k C
  (P).centralizer.unitsEquiv.trans (MulEquiv.subgroupCongr (pointed_centralizer_units k))

theorem invertibles_nondegenerate_iff_metric :
    letI := finiteUnits k C
    IsMugerNondegenerate (P).Category ↔ (fusionForm k C).IsMetric := by
  let := finiteUnits k C
  rw [nondegenerate_iff_inf_centralizer, PreMetricForm.isMetric_iff_radical_eq_bot,
    ← pointed_centralizer_units, unitSubgroup_eq_bot_iff]

/-- Perfection of the centralizer also suffices for nondegeneracy
of the pointed part. -/
theorem invertibles_centralizer_perfect_iff :
    Subsingleton (Skeleton (P).centralizer.Category)ˣ ↔ IsMugerNondegenerate (P).Category := by
  rw [subsingleton_units_iff, unitSubgroup_eq_bot_iff, nondegenerate_iff_inf_centralizer]

end CatLib.ClosedSimpleClasses
